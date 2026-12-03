import { defineTest } from '#harness';
import { serialize, find, findAll, fire, types } from './renderer.js';

export default defineTest({
	spec: ["renderer.cross.error"],
	description: "In development mode, rendering content of a custom renderer without embed inside the DOM throws renderer_cannot_cross (server mode excluded: nothing crosses during server rendering)",
	kind: 'runtime',
	compileOptions: { dev: true, experimental: { customRenderer: true } },
		modes: ['client', 'hydrate'],
		runtimeError: 'renderer_cannot_cross'
});
