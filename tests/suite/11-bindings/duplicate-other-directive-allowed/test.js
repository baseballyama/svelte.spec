import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.duplicate'],
	description: 'class: and style: directives with the binding name are not duplicates of it',
	kind: 'compile',
	warnings: []
});
