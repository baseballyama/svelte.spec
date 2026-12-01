import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.missing-attribute.href'],
	description: 'id, name, aria-disabled=true or a spread suppress the warning',
	kind: 'compile',
	warnings: []
});
