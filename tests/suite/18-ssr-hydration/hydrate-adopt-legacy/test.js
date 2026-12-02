import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydrate.adopt', 'api.hydrate.interactive', 'api.hydrate.returns'],
	description: 'hydrate of a legacy-mode component adopts the server-rendered elements, returns its exports (functions and constants), attaches on: handlers and updates through reactive statements (port of hydration/basic and hydration/event-handler; hydrate only: hydrates a copy of the server output)',
	kind: 'runtime',
	modes: ['hydrate'],
	props: { name: 'x' },
	html: '<h1>Hello x!</h1> <button>0 0</button>',
	async test({ target, instance, assert, document }) {
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		const h1 = d.querySelector('h1');
		const button = d.querySelector('button');
		const exports = hydrate(Self, { target: d, props: { name: 'x' } });
		flushSync();
		assert.equal(d.querySelector('h1'), h1);
		assert.equal(d.querySelector('button'), button);
		assert.equal(exports.get(), 'x 0');
		button.click();
		flushSync();
		assert.htmlEqual(d.innerHTML, '<h1>Hello x!</h1> <button>1 2</button>');
		assert.equal(exports.get(), 'x 1');
		await unmount(exports);
		d.remove();
	}
});
