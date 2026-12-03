import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.accesskey', 'a11y.attr.lowercase-name'],
	description: 'accessKey is reported (name lowercased) (ported from validator/a11y-no-access-key)',
	kind: 'compile-warning',
	warnings: ['a11y_accesskey']
});
