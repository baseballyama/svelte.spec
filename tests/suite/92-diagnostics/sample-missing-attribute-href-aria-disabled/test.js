import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.missing-attribute.href'],
	description: 'An a element without href but with aria-disabled="true" is not reported (ported from validator/a11y-missing-attribute-href-aria-disabled)',
	kind: 'compile',
	warnings: []
});
