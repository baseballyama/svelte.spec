import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.attr.dynamic'],
	description: 'Dynamic attribute values are not validated',
	kind: 'compile',
	warnings: []
});
