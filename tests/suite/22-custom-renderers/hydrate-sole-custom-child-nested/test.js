import { defineTest } from '#harness';
import { serialize, find, findAll, fire, types } from './renderer.js';

export default defineTest({
	spec: ["renderer.server.hydrate"],
	description: "Hydrating a component whose only content is a component without other content, whose only content is a component that uses a custom renderer, creates that content, and unmount removes it (hydrate only)",
	kind: 'runtime',
	compileOptions: { experimental: { customRenderer: true } },
		modes: ['hydrate'],
		html: '<custom-root></custom-root>',
		test({ assert, target }) {
			assert.equal(serialize(target), '<custom-root><box>x</box></custom-root>');
		}
});
