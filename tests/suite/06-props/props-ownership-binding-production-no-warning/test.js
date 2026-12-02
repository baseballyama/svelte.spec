import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.ownership.binding'],
	description: 'In production mode, the situation that triggers ownership_invalid_binding in development mode emits no warning',
	kind: 'runtime',
	runtimeWarnings: [],
	html: '<p>0</p>'
});
