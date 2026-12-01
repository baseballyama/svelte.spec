import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.global","scope.resolution"],
	description: "The shorthand style: directive is a reference, so style:$color is a dollar reference to an undeclared lowercase store",
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: "global_reference_invalid" }
});
