import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.role.effective', 'a11y.supports-props.explicit'],
	description: 'The effective role is the first known non-abstract token',
	kind: 'compile-warning',
	warnings: ['a11y_role_supports_aria_props']
});
