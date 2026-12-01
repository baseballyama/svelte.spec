import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.void-content-warning'],
	description: 'No warning for a void tag without content, nor for a non-void tag with content',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<input><div>content</div>',
	runtimeWarnings: []
});
