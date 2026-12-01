import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.media.paused'],
	description: 'If the promise returned by play() rejects, the binding is set back to true and the rejection is rethrown',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	runtimeError: 'play_rejected',

	async test({ target, assert, flushSync }) {
		const [audio] = target.querySelectorAll('audio');
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const error = new Error('not allowed');
		error.code = 'play_rejected';
		audio.play = () => Promise.reject(error);
		button.click();
		flushSync();
		assert.equal(output.textContent, 'false');
		await new Promise((r) => setTimeout(r, 0));
		flushSync();
		assert.equal(output.textContent, 'true');
	}
});
