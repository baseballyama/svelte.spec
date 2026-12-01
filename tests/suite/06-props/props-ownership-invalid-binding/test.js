import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.ownership.binding'],
	description: 'Binding a child to a state proxy prop that the component itself received without bind: warns in development mode',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<p>0</p>',
	runtimeWarnings: ['ownership_invalid_binding']
});
