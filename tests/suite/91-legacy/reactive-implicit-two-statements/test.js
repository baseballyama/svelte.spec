import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.implicit-declaration'],
	description: 'Two statements that assign the same undeclared name declare one binding',
	kind: 'runtime',
	html: '<p>2</p>'
});
