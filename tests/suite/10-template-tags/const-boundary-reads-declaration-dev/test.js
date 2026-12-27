import { defineTest } from '#harness';

export default defineTest({
	spec: ['decl.const-order'],
	description:
		'In development mode, a const tag in the content of svelte:boundary can read a preceding declaration tag',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<p>11</p>'
});
