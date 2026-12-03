import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.unused.ignore', 'css.unused.warning'],
	description: "A svelte-ignore comment separated from the style element by non-white-space text does not immediately precede it, so css_unused_selector is still emitted",
	kind: 'compile-warning',
	warnings: ['css_unused_selector']
});
