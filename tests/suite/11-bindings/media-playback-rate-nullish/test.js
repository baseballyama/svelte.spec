import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.media.playback-rate'],
	description: 'bind:playbackRate with an undefined bound value does not change the element rate, and assigns the element rate once the element has been inserted, as bind:volume assigns the element volume (client and hydrate: media bindings are not rendered on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert }) {
		const [video] = target.querySelectorAll('video');
		const [output] = target.querySelectorAll('output');
		assert.equal(video.playbackRate, 1);
		assert.equal(output.textContent, '1 1');
	}
});
