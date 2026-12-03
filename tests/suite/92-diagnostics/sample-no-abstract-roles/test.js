import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.no-abstract-role'],
	description: 'Each abstract role is reported (ported from validator/a11y-no-abstract-roles)',
	kind: 'compile-warning',
	warnings: [
		'a11y_no_abstract_role',
		'a11y_no_abstract_role',
		'a11y_no_abstract_role',
		'a11y_no_abstract_role',
		'a11y_no_abstract_role',
		'a11y_no_abstract_role',
		'a11y_no_abstract_role',
		'a11y_no_abstract_role',
		'a11y_no_abstract_role',
		'a11y_no_abstract_role',
		'a11y_no_abstract_role',
		'a11y_no_abstract_role'
	]
});
