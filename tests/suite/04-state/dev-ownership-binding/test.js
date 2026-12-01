import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.dev.ownership-binding"],
	description: "Binding an unbound prop that holds a state proxy to a child warns in development mode",
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<p>a</p>',
	runtimeWarnings: ['ownership_invalid_binding']
});
