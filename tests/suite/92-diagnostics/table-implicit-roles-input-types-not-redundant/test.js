import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.redundant-role'],
	description: "Near miss of table-implicit-roles-input-types-redundant: with a list attribute, email, search, tel, text and url lose their table role; an input type compared case-sensitively (Text), types not in the table, an empty type and no type give no implicit role, so the role is not redundant",
	kind: 'compile',
	warnings: []
});
