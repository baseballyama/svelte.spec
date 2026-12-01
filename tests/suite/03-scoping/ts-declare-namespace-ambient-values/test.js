import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.invalid.namespace","ts.erase.declarations"],
	description: "Declarations inside declare namespace and declare module are ambient and erased (reference defect: rejected)",
	kind: 'compile',
	compileOptions: {runes: true},
	warnings: []
});
