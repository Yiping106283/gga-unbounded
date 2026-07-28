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

val make_random_oracle : string -> sort list -> sort -> ro_discipline -> random_oracle_decl
val string_of_sort : sort -> string
