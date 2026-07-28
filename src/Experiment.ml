open Core
open Watom

type sort =
  | Message
  | Scalar
  | Group of group_name
[@@deriving compare, sexp]

type ro_discipline =
  | Lazy_table
  | Unique_queries
[@@deriving compare, sexp]

type random_oracle_decl = {
  ro_name : string;
  ro_domain : sort list;
  ro_codomain : sort;
  ro_discipline : ro_discipline;
}
[@@deriving compare, sexp]

let string_of_sort = function
  | Message -> "Msg"
  | Scalar -> "Fp"
  | Group G1 -> "G1"
  | Group G2 -> "G2"
  | Group GT -> "GT"

let make_random_oracle name domain codomain discipline =
  if String.is_empty name then
    failwith "Random-oracle name must not be empty.";
  if List.is_empty domain then
    failwith (Printf.sprintf "Random oracle %s needs a non-empty domain." name);
  { ro_name = name;
    ro_domain = domain;
    ro_codomain = codomain;
    ro_discipline = discipline }
