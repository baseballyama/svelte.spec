import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.intro', 'svelte-element.attributes'],
	description: 'A transition on a svelte:element inside an if block plays its intro when the block shows it and its outro when the block hides it (client only: transitions are a client feature)',
	kind: 'runtime',
	modes: ['client'],
	test({ target, flushSync, raf, assert }) {
		const button = target.querySelector('button');
		raf.tick(0);
		button.click();
		flushSync();
		const h1 = target.querySelector('h1');
		assert.equal(h1.style.opacity, '0');
		raf.tick(50);
		assert.equal(h1.style.opacity, '0.5');
		raf.tick(100);
		assert.equal(h1.style.opacity, '');
		button.click();
		flushSync();
		raf.tick(150);
		assert.equal(h1.style.opacity, '0.5');
		assert.equal(h1.isConnected, true);
		raf.tick(200);
		assert.equal(target.querySelector('h1'), null);
	}
});
