import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.unknown-role'],
	description: 'Unknown role values are reported (ported from validator/a11y-aria-role)',
	kind: 'compile-warning',
	warnings: ['a11y_unknown_role', 'a11y_unknown_role']
});
