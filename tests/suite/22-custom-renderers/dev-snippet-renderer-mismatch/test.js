import { defineTest } from '#harness';
import { serialize, find, findAll, fire, types } from './renderer.js';

export default defineTest({
	spec: ["renderer.snippet.mismatch"],
	description: "In development mode, rendering a snippet created with createRawSnippet with a render tag in a component that uses a custom renderer throws snippet_renderer_mismatch (server mode excluded: the component does not render on the server)",
	kind: 'runtime',
	compileOptions: { dev: true, experimental: { customRenderer: true } },
		modes: ['client', 'hydrate'],
		runtimeError: 'snippet_renderer_mismatch'
});
