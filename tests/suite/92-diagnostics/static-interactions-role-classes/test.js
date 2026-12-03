import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.static-interactions', 'a11y.unknown-role', 'a11y.no-abstract-role'],
	description: 'A static element with role generic or an unknown role is reported for interactions; with an abstract role it is not',
	kind: 'compile-warning',
	warnings: ['a11y_no_static_element_interactions', 'a11y_no_static_element_interactions', 'a11y_unknown_role', 'a11y_no_abstract_role']
});
