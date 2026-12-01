import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.invalid.namespace","ts.erase.declarations"],
	description: "Near miss: namespaces with only types, declare module and declare global are erased",
	kind: 'compile',
	compileOptions: {runes: true},
	warnings: []
});
