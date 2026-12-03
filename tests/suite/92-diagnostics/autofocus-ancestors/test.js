import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.autofocus'],
	description: 'autofocus is reported on a svelte:element and whatever its value; components and snippets between an input and its dialog ancestor are skipped',
	kind: 'compile-warning',
	warnings: ['a11y_autofocus', 'a11y_autofocus']
});
