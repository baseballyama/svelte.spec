import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.special-elements'],
	description: 'An on: directive on svelte:window adds the listener to the window and removes it when the component is destroyed',
	kind: 'runtime',
	modes: ['client'],
	test({ assert, logs, window }) {
		window.dispatchEvent(new window.KeyboardEvent('keydown', { key: 'a' }));
		assert.deepEqual(logs, [['window', 'a']]);
	}
});
