import { defineTest } from '#harness';
import { serialize, find, findAll, fire, types } from './renderer.js';

export default defineTest({
	spec: ["renderer.select.resolution","renderer.select.default-export"],
	description: "The renderer module is resolved relative to the component, and the renderer is its default export",
	kind: 'runtime',
	compileOptions: { experimental: { customRenderer: true } },
		html: '<div><nested-root></nested-root></div>',
		ssrHtml: '<div></div>',
		test({ assert, target }) {
			assert.equal(serialize(target), '<div><nested-root><box>nested</box></nested-root></div>');
		}
});
