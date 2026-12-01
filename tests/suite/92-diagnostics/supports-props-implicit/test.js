import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.supports-props.implicit'],
	description: 'An ARIA attribute not supported by the implicit role',
	kind: 'compile-warning',
	warnings: ['a11y_role_supports_aria_props_implicit', 'a11y_role_supports_aria_props_implicit', 'a11y_role_supports_aria_props_implicit']
});
