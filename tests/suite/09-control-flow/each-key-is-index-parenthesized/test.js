import { defineTest } from '#harness';

export default defineTest({
	spec: ["each.keyed-determination"],
	description: "Parentheses around the index used as key are removed: the block is unkeyed and needs no as clause",
	kind: 'compile',
	compileOptions: {"runes":true},
	warnings: []
});
