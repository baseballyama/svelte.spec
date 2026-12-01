import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.accesskey'],
	description: 'accesskey is reported',
	kind: 'compile-warning',
	warnings: ['a11y_accesskey', 'a11y_accesskey']
});
