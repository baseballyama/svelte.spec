import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.early.placement', 'props.decl.kinds'],
	description: 'The $props() declarator may share a declaration with other declarators',
	kind: 'compile',
	warnings: []
});
