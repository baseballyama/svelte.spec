import { defineTest } from '#harness';
import { findAll } from './renderer.js';

export default defineTest({
	spec: ['renderer.cross.shared-container-nested'],
	description: 'When moving the content of crossings in one shared container moves host nodes of crossings in another shared container (DOM > a > b), the second container is synchronized too, until nothing moves',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { customRenderer: true } },
	html: '<output></output>',
	async test({ assert, instance, flushSync, tick }) {
		const order = () => findAll(instance.scene_b, 'g').map((g) => g.children[0].data).join('');
		const singleton = instance.start();
		flushSync();
		assert.equal(order(), 'x');
		instance.show();
		flushSync();
		await new Promise((f) => setTimeout(f, 0));
		assert.equal(order(), 'xab');
		instance.reverse();
		flushSync();
		assert.equal(order(), 'xba');
		await instance.unmount(singleton);
	}
});
