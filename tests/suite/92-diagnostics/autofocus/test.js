import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.autofocus'],
	description: 'autofocus is reported outside dialog; only the nearest element ancestor counts',
	kind: 'compile-warning',
	warnings: ['a11y_autofocus', 'a11y_autofocus']
});
