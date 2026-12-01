import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.attr.handlers'],
	description: 'Capture event attributes contribute names such as clickcapture, which no rule looks for',
	kind: 'compile',
	warnings: []
});
