import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.select-multiple'],
	description: 'A valueless multiple attribute is static',
	kind: 'compile',
	warnings: []
});
