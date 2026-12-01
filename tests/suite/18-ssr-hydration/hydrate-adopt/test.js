import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydrate.adopt', 'api.hydrate.interactive', 'api.hydrate.returns'],
	description: 'hydrate adopts the server-rendered elements, attaches handlers to them, updates them and returns the exports (hydrate only: the test hydrates a copy of the server output)',
	kind: 'runtime',
	modes: ['hydrate'],
	html: '<p class="a">L</p> <button>0</button>',
	async test({ target, instance, assert, document }) {
		assert.equal(instance.hello(), 'hi L');
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		const p = d.querySelector('p');
		const button = d.querySelector('button');
		const exports = hydrate(Self, { target: d });
		flushSync();
		assert.equal(d.querySelector('p'), p);
		assert.equal(d.querySelector('button'), button);
		assert.equal(d.querySelectorAll('p').length, 1);
		assert.equal(d.querySelectorAll('button').length, 1);
		assert.equal(exports.hello(), 'hi L');
		button.click();
		flushSync();
		assert.equal(button.textContent, '1');
		assert.equal(d.querySelector('button'), button);
		await unmount(exports);
		d.remove();
	}
});
