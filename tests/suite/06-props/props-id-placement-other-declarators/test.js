import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.id.early.placement'],
	description: 'A $props.id() declarator may share its declaration with other declarators',
	kind: 'compile',
	warnings: []
});
