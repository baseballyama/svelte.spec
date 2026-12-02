import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.ownership.binding'],
	description: 'No ownership_invalid_binding when the prop value passed on with bind: is not a state proxy',
	kind: 'runtime',
	compileOptions: { dev: true },
	runtimeWarnings: [],
	html: '<p>0</p>'
});
