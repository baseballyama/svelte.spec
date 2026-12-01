import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.ignore.text-between"],
	description: "A comment before the script also applies to the first node after it, since the script is not a node of the fragment",
	kind: 'compile',
	compileOptions: { runes: true },
	warnings: []
});
