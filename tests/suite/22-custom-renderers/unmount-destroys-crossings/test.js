import { defineTest } from '#harness';
import { serialize, find, findAll, fire, types } from './renderer.js';

export default defineTest({
	spec: ["renderer.cross.teardown","renderer.mount.unmount"],
	description: "Unmounting the root removes the content of every crossing and calls every destroy",
	kind: 'runtime',
	compileOptions: { experimental: { customRenderer: true } },
		html: '<custom-root></custom-root><custom-root></custom-root>',
		ssrHtml: '',
		async test({ assert, target, instance }) {
			const { rstate: state } = instance;
			const svelte = await import('svelte');
			assert.equal(state.open, 4);
			const containers = state.connections.map((c) => c.container).filter(Boolean);
			await svelte.unmount(instance);
			assert.equal(state.open, 0);
			for (const c of containers) assert.deepEqual(c.children, []);
		}
});
