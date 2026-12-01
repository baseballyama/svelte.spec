import { defineTest } from '#harness';
import { serialize, find, findAll, fire, types } from './renderer.js';

export default defineTest({
	spec: ["renderer.cross.context"],
	description: "Context set on one side of a crossing is visible on the other side, in both directions",
	kind: 'runtime',
	compileOptions: { experimental: { customRenderer: true } },
		html: '<custom-root></custom-root>',
		ssrHtml: '',
		test({ assert, target }) {
			assert.equal(serialize(target), '<custom-root><box>from main<dom-host><p>from main from scene</p></dom-host></box></custom-root>');
		}
});
