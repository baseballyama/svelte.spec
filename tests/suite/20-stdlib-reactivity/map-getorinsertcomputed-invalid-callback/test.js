import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.map.getorinsertcomputed', 'lib.reactivity.map.getorinsertcomputed-callable'],
	description:
		'getOrInsertComputed throws a TypeError for a callback that is not callable, also when the key is present, as Map.prototype.getOrInsertComputed does (client only: the server class is the host Map)',
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert }) {
		const map = new module.SvelteMap([['present', 1]]);
		for (const callback of [undefined, null, 0, 'callback', {}]) {
			for (const key of ['present', 'missing']) {
				assert.throws(() => map.getOrInsertComputed(key, callback), TypeError);
			}
		}
		assert.deepEqual([...map], [['present', 1]]);
	}
});
