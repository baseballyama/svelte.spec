import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.mouse-events.mouseover'],
	description: 'focus, focusin or a spread suppress the warning',
	kind: 'compile',
	warnings: []
});
