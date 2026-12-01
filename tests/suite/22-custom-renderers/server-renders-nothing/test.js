import { defineTest } from '#harness';
import { serialize, find, findAll, fire, types } from './renderer.js';

export default defineTest({
	spec: ["renderer.server.renders-nothing","renderer.server.no-script"],
	description: "On the server, a component that uses a custom renderer renders nothing and its script does not run; the DOM around it is rendered",
	kind: 'runtime',
	compileOptions: { experimental: { customRenderer: true } },
		html: '<p>before</p> <div><custom-root></custom-root></div> <p>after</p>',
		ssrHtml: '<p>before</p> <div></div> <p>after</p>',
		test({ assert, logs, target }) {
			assert.deepEqual(logs, [['scene', 1]]);
			assert.equal(serialize(target), '<p>before</p> <div><custom-root><box>1</box></custom-root></div> <p>after</p>');
		},
		testServer({ assert, logs }) {
			assert.deepEqual(logs, []);
		}
});
