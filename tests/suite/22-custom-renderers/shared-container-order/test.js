import { defineTest } from '#harness';
import { serialize, find, findAll, fire, types } from './renderer.js';

export default defineTest({
	spec: ["renderer.cross.shared-container"],
	description: "The contents of crossings that share a container are kept in the order of their host nodes, after the initial render and after updates",
	kind: 'runtime',
	compileOptions: { experimental: { customRenderer: true } },
		modes: ['client', 'hydrate'],
		async test({ assert, instance, flushSync, tick, logs }) {
			const order = () => findAll(instance.shared, 'box').map((b) => b.children[0].data).join(',');
			await tick();
			assert.equal(order(), '1,2,3');
			instance.showFirst();
			flushSync();
			await tick();
			assert.equal(order(), '0,1,2,3');
			instance.reorder();
			flushSync();
			assert.equal(order(), '0,3,1,2');
			assert.equal(logs.at(-1), '0,3,1,2');
			instance.remove();
			flushSync();
			assert.equal(order(), '2');
		}
});
