import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.value'],
	description: 'In development mode, $inspect(...) used as an expression evaluates to undefined',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<p>undefined</p>'
});
