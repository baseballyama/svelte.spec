import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.unmount.hydrated', 'api.hydrate.surrounding'],
	description: 'unmount of a hydrated instance whose target has other nodes before and after the server output removes only the adopted nodes of the instance (hydrate only: hydrates a copy of the server output)',
	kind: 'runtime',
	modes: ['hydrate'],
	async test({ target, instance, assert, document }) {
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = '<em>before</em>' + target.innerHTML + '<em>after</em>';
		document.body.appendChild(d);
		const p = d.querySelector('p');
		const exports = hydrate(Self, { target: d });
		flushSync();
		assert.equal(d.querySelector('p'), p);
		await unmount(exports);
		assert.htmlEqual(d.innerHTML, '<em>before</em><em>after</em>');
		assert.equal(p.isConnected, false);
		d.remove();
	}
});
