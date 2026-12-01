import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.mouse-events.mouseout'],
	description: 'blur or focusout suppress the warning',
	kind: 'compile',
	warnings: []
});
