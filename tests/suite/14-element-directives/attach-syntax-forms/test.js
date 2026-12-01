import { defineTest } from '#harness';

export default defineTest({
	spec: ['attach.syntax'],
	description: 'Attach tags with white space and line terminators inside the braces, several attach tags, and attach tags among attributes are accepted on elements, components (including svelte:component) and special elements',
	kind: 'compile',
	warnings: ['svelte_component_deprecated']
});
