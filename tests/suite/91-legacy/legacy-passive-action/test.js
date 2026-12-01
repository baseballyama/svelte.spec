import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.passive'],
	description: 'The passive and nonpassive actions of svelte/legacy add a listener for the given event type with passive set to true or false; client and hydrate only, because the test observes the listener options',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { runes: true },
	async test({ target, assert, logs, window, flushSync }) {
		flushSync();
		await Promise.resolve();
		assert.deepEqual(logs, [['add', 'touchstart', true], ['add', 'touchmove', false]]);
		logs.length = 0;
		const div = target.querySelector('div');
		div.dispatchEvent(new window.Event('touchstart', { cancelable: true }));
		div.dispatchEvent(new window.Event('touchmove', { cancelable: true }));
		assert.deepEqual(logs, [['touchstart', false], ['touchmove', true]]);
	}
});
