import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.unused.ignore'],
	description: 'A svelte-ignore comment that lists css_unused_selector among other codes, followed by blank lines, suppresses the warning',
	kind: 'compile',
	warnings: []
});
