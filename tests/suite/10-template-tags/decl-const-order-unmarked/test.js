import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.const-order"],
	description: "In an unmarked legacy component, a const tag can read a declaration tag that precedes it in the same fragment",
	kind: "runtime",
	html: "<p>2</p>"
});
