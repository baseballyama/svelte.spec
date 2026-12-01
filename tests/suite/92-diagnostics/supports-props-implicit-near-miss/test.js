import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.supports-props.implicit'],
	description: 'Elements without an implicit role, and supported properties, are fine',
	kind: 'compile',
	warnings: []
});
