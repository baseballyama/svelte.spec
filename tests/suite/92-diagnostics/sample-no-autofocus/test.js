import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.autofocus'],
	description: 'autofocus outside a dialog is reported (ported from validator/a11y-no-autofocus)',
	kind: 'compile-warning',
	warnings: ['a11y_autofocus']
});
