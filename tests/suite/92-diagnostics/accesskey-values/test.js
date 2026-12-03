import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.accesskey'],
	description: 'accesskey is reported whatever its value: empty, dynamic or absent',
	kind: 'compile-warning',
	warnings: ['a11y_accesskey', 'a11y_accesskey', 'a11y_accesskey']
});
