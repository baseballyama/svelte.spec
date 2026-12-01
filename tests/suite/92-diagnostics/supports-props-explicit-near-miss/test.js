import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.supports-props.explicit'],
	description: 'Supported and global properties, and unknown roles, are fine',
	kind: 'compile-warning',
	warnings: ['a11y_unknown_role']
});
