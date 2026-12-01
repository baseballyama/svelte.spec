import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.aria-type.number'],
	description: 'ToNumber is used: hexadecimal and surrounding white space are accepted',
	kind: 'compile',
	warnings: []
});
