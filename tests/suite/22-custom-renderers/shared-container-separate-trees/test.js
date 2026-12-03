import { defineTest } from '#harness';
import { findAll } from './renderer.js';

export default defineTest({
	spec: ['renderer.cross.shared-container'],
	description: 'When crossings that share a container have host nodes in two host trees (a keyed list mounted into a detached element, and a keyed list in the target), the crossings of each tree follow the tree order of their host nodes, through reorders of either tree; the relative order of the two trees is implementation-defined and not checked (client and hydrate: the lists are created after the mount)',
	kind: 'runtime',
	compileOptions: { experimental: { customRenderer: true } },
	modes: ['client', 'hydrate'],
	async test({ assert, instance, flushSync, tick }) {
		const order = () => findAll(instance.shared, 'box').map((b) => b.children[0].data).join('');
		/** the order of the crossings of each tree */
		const trees = () => [order().replace(/[abc]/g, ''), order().replace(/[xyz]/g, '')];
		const detached = instance.mountDetached();
		try {
			flushSync();
			await tick();
			assert.deepEqual(trees(), ['xyz', '']);
			instance.show();
			flushSync();
			await tick();
			assert.deepEqual(trees(), ['xyz', 'abc']);
			detached.reverse();
			flushSync();
			await tick();
			assert.deepEqual(trees(), ['zyx', 'abc']);
			instance.reverse();
			flushSync();
			await tick();
			assert.deepEqual(trees(), ['zyx', 'cba']);
			detached.reverse();
			instance.reverse();
			flushSync();
			await tick();
			assert.deepEqual(trees(), ['xyz', 'abc']);
			assert.equal(order().length, 6);
		} finally {
			await detached.destroy();
		}
	}
});
