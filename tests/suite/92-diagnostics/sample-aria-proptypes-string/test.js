import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.aria-type.string', 'a11y.attr.dynamic'],
	description: 'String ARIA attributes accept any non-empty static value and any dynamic value (ported from validator/a11y-aria-proptypes-string)',
	kind: 'compile',
	warnings: []
});
