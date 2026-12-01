import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.ignore.unknown-code"],
	description: "Each comment that applies to a node reports its unknown codes",
	kind: 'compile-warning',
	compileOptions: { runes: true },
	warnings: ['unknown_code', 'unknown_code']
});
