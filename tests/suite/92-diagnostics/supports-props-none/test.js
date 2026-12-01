import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.supports-props.explicit'],
	description: 'The role none supports no ARIA property at all',
	kind: 'compile-warning',
	warnings: ['a11y_role_supports_aria_props']
});
