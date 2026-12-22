extern bool static_assert(bool check, string message);
const bool rejected = static_assert(false, "fixture assertion");
