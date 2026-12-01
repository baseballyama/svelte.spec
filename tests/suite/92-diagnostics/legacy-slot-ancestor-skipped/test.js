import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.figcaption-parent', 'a11y.autofocus'],
	description: 'A legacy slot element is skipped when looking for the closest element ancestor',
	kind: 'compile',
	warnings: []
});
