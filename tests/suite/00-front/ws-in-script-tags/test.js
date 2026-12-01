import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.ws.in-tags","notation.external.program.end-tag"],
	description: "U+3000 separates the name and lang attribute of a script start tag (so lang=\"ts\" applies), and may precede > in </script>",
	kind: "runtime",
	compileOptions: {"runes":true},
	html: "<p>1</p>"
});
