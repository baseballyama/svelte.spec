import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.ownership.binding'],
	description: 'Passing a binding on through an unbroken chain of bind: directives does not warn',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<p>0</p>',
	runtimeWarnings: []
});
