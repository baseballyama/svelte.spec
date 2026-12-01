import { defineTest } from '#harness';
import { serialize, find, findAll, fire, types } from './renderer.js';

export default defineTest({
	spec: ["renderer.cross.boundary"],
	description: "An error thrown while rendering a guest is handled by the nearest boundary on the host side",
	kind: 'runtime',
	compileOptions: { experimental: { customRenderer: true } },
		modes: ['client', 'hydrate'],
		html: '<p>dom caught from scene</p>',
		test({ assert, target }) {
			assert.equal(serialize(target), '<p>dom caught from scene</p>');
		}
});
