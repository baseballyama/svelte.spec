import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.redundant-role.nested'],
	description: 'Only the nearest element ancestor counts for banner and contentinfo: components and snippets are skipped, a div is not skipped, and nav is not section or article',
	kind: 'compile-warning',
	warnings: ['a11y_no_redundant_roles', 'a11y_no_redundant_roles']
});
