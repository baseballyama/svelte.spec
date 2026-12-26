import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.store.fromstore.reactive'],
	description:
		'Deriveds that are read only outside effects give the current value of the store, also after the subscription may have ended because one of them stopped reading the other',
	kind: 'runtime',
	modes: ['client'],
	async test({ module: m, assert }) {
		assert.deepEqual(m.read(), [1, 1]);
		m.off();
		assert.deepEqual(m.read(), [1, 'none']);
		await new Promise((resolve) => setTimeout(resolve, 0));
		m.store.set(2);
		assert.deepEqual(m.read(), [2, 'none']);
		await new Promise((resolve) => setTimeout(resolve, 0));
		m.store.set(3);
		assert.deepEqual(m.read(), [3, 'none']);
	}
});
