import { defineTest } from '#harness';

export default defineTest({
	spec: ["each.key-without-as","each.keyed-determination"],
	description: "A key that is exactly the index identifier does not make the block keyed, so no as clause is needed",
	kind: 'compile',
	compileOptions: {"runes":true},
	warnings: []
});
