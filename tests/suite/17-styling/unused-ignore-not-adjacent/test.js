import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.unused.ignore', 'css.unused.warning'],
	description: 'A svelte-ignore comment that is separated from the style element by an element does not suppress css_unused_selector',
	kind: 'compile-warning',
	warnings: ['css_unused_selector']
});
