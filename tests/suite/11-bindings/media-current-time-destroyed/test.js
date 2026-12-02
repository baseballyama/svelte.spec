import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.media.current-time'],
	description: 'bind:currentTime assigns after timeupdate, and stops assigning once the binding has been destroyed (from the Svelte test bind-current-time-remove-listener)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync, logs }) {
		const audio = target.querySelector('audio');
		const [button] = target.querySelectorAll('button');
		Object.defineProperty(audio, 'currentTime', { value: 10, configurable: true, writable: true });
		audio.dispatchEvent(new window.Event('timeupdate'));
		flushSync();
		assert.deepEqual(logs, [['set', 10]]);
		button.click();
		flushSync();
		audio.currentTime = 20;
		audio.dispatchEvent(new window.Event('timeupdate'));
		flushSync();
		assert.deepEqual(logs, [['set', 10]]);
	}
});
