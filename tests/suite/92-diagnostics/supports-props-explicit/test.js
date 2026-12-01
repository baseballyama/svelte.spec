import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.supports-props.explicit'],
	description: 'An ARIA attribute not supported by the explicit role',
	kind: 'compile-warning',
	warnings: ['a11y_role_supports_aria_props']
});
