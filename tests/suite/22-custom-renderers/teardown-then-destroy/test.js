import { defineTest } from '#harness';
import { serialize, find, findAll, fire, types } from './renderer.js';

export default defineTest({
	spec: ["renderer.cross.teardown"],
	description: "When a crossing is destroyed, its node is removed from the host tree and its content from the container before destroy is called",
	kind: 'runtime',
	compileOptions: { experimental: { customRenderer: true } },
		html: '<div><custom-root></custom-root></div>',
		ssrHtml: '<div></div>',
		async test({ assert, target, instance, flushSync }) {
			const { rstate: state } = instance;
			assert.equal(state.open, 2);
			const root = target.querySelector('custom-root');
			instance.hide();
			flushSync();
			assert.equal(root.parentNode, null);
			assert.equal(state.open, 0);
			// the host node of the inner crossing was inside the content of the outer one, which was removed
			assert.deepEqual(state.trace.filter((t) => t.startsWith('destroy')).map((t) => t.replace(/ (at|de)tached/, '')), ['destroy host 0', 'destroy embed 0']);
			assert.ok(state.trace.includes('destroy embed detached 0'));
		}
});
