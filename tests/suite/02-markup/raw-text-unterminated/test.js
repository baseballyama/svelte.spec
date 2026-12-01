import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.raw-text.unterminated"],
	description: "A nested script element without `</script>` is rejected",
	kind: "compile-error",
	error: {"code":"expected_token"}
});
