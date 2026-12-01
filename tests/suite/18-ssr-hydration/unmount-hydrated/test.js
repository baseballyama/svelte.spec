import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.unmount.hydrated'],
	description: 'unmount accepts the exports of a hydrated instance, removes the adopted nodes and runs its teardown (hydrate only: tests a hydrated instance)',
	kind: 'runtime',
	modes: ['hydrate'],
	html: '<p>hydrated</p> <button>click</button>',
	async test({ target, instance, assert, logs }) {
		const p = target.querySelector('p');
		await instance.api.unmount(instance);
		assert.equal(p.isConnected, false);
		assert.equal(target.querySelectorAll('*').length, 0);
		assert.equal(target.textContent.trim(), '');
		assert.deepEqual(logs, ['destroyed']);
	}
});
