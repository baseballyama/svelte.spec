import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.ignore.script-element","markup.ignore.unknown-code"],
	description: "An unknown code in a comment before the script is reported once; the script is last, so the comment applies to no other node (expected to fail on the reference, which crashes with an internal error)",
	kind: 'compile-warning',
	compileOptions: { runes: true },
	warnings: ['unknown_code']
});
