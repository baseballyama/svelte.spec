import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.ignore.legacy-table","markup.ignore.legacy-code"],
	description: "In runes mode a legacyCodes table entry is reported with legacy_code and suppresses nothing",
	kind: 'compile-warning',
	compileOptions: { runes: true },
	warnings: ['legacy_code', 'attribute_avoid_is']
});
