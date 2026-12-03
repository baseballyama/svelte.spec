import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.redundant-role'],
	description: "Near miss of table-implicit-roles-menuitem-redundant: a menuitem without type, with an empty or other type, a type compared case-sensitively (Command), or a role that differs from the implicit one of its type is not reported",
	kind: 'compile',
	warnings: []
});
