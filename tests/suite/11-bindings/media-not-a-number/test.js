import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.media.volume', 'bind.media.playback-rate', 'bind.media.current-time'],
	description: 'A bound value whose ToNumber is NaN does not set volume, playbackRate or currentTime; volume and currentTime keep the bound value (no animation frame is run), while bind:playbackRate assigns the element rate once after insertion (client and hydrate: media bindings are not rendered on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert }) {
		const [video] = target.querySelectorAll('video');
		const [output] = target.querySelectorAll('output');
		assert.equal(video.volume, 1);
		assert.equal(video.playbackRate, 1);
		assert.equal(video.currentTime, 0);
		assert.equal(output.textContent, 'abc 1 abc');
	}
});
