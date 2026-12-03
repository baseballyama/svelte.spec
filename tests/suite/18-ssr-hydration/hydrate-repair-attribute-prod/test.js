import { defineTest } from '#harness';

export default defineTest({
	spec: ['hydrate.attribute.repair', 'attr.runtime.hydration-src'],
	description: 'In production mode, dynamic attributes take their client value during hydration (changed, and removed by null), while src keeps the server value, and no warning is emitted (hydrate only: hydrates with props that differ from the server render)',
	kind: 'runtime',
	modes: ['hydrate'],
	async test({ target, instance, assert, document }) {
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		const div = d.querySelector('div');
		const img = d.querySelector('img');
		const exports = hydrate(Self, { target: d, props: { value: 'b' } });
		flushSync();
		assert.equal(d.querySelector('div'), div);
		assert.equal(d.querySelector('img'), img);
		assert.equal(div.getAttribute('title'), 'b');
		assert.equal(div.getAttribute('class'), 'c-b');
		assert.equal(div.hasAttribute('data-x'), false);
		assert.equal(img.getAttribute('src'), '/a.png');
		await unmount(exports);
		d.remove();
	}
});
