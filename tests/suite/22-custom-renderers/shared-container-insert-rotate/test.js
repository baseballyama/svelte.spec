import { defineTest } from '#harness';
import { findAll } from './renderer.js';

export default defineTest({
	spec: ['renderer.cross.shared-container'],
	description: 'The contents of crossings that share a container follow the order of their host nodes when a crossing is created in the middle of the list, when the list is rotated, when an item in the middle is removed and when it is reversed (server: the components that use a custom renderer render nothing)',
	kind: 'runtime',
	compileOptions: { experimental: { customRenderer: true } },
	modes: ['client', 'hydrate'],
	async test({ assert, instance, flushSync, tick }) {
		const order = () => findAll(instance.shared, 'box').map((b) => b.children[0].data).join('');
		await tick();
		assert.equal(order(), 'abc');
		for (const [step, expected] of [['insert', 'axbc'], ['rotate', 'caxb'], ['remove', 'cab'], ['reverse', 'bac'], ['insert', 'bxac']]) {
			instance[step]();
			flushSync();
			await tick();
			assert.equal(order(), expected, step);
		}
	}
});
