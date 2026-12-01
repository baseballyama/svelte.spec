import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.supports-props.explicit', 'a11y.no-abstract-role'],
	description: 'An abstract effective role is checked too',
	kind: 'compile-warning',
	warnings: ['a11y_no_abstract_role', 'a11y_role_supports_aria_props']
});
