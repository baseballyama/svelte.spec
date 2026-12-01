import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.media.paused'],
	description: 'paused takes the element value when nullish, calls play() or pause() when the bound value disagrees with the element, and is read back on play, pause and canplay',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync, logs }) {
		const [a, b] = target.querySelectorAll('audio');
		const [play, pause] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(output.textContent, 'true true');

		let is_paused = true;
		Object.defineProperty(b, 'paused', { configurable: true, get: () => is_paused });
		b.play = () => {
			console.log('play');
			is_paused = false;
			return Promise.resolve();
		};
		b.pause = () => {
			console.log('pause');
			is_paused = true;
		};

		play.click();
		flushSync();
		pause.click();
		flushSync();
		assert.deepEqual(logs, ['play', 'pause']);

		Object.defineProperty(a, 'paused', { configurable: true, value: false });
		a.dispatchEvent(new window.Event('play'));
		flushSync();
		assert.equal(output.textContent, 'false true');
	}
});
