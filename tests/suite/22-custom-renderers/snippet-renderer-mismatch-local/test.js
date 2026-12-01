import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.snippet.mismatch'],
	description: 'A render tag whose expression is a locally declared function that is not a snippet throws snippet_renderer_mismatch in a component that uses a custom renderer (server mode excluded: the component does not render on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { customRenderer: true } },
	runtimeError: 'snippet_renderer_mismatch'
});
