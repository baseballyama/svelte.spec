import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.scope.hoisting"],
	description: "A snippet can be rendered before its declaration in the same fragment, including from a nested fragment",
	kind: "runtime",
	html: "<i>a</i><div><i>b</i></div>"
});
