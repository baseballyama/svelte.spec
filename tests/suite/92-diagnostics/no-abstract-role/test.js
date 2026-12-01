import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.no-abstract-role'],
	description: 'Abstract roles are forbidden',
	kind: 'compile-warning',
	warnings: ['a11y_no_abstract_role']
});
