import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.erase.declarations"],
	description: "A class index signature is erased (reference defect: internal error)",
	kind: 'compile',
	compileOptions: {runes: true},
	warnings: []
});
