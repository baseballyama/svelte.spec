import { defineTest } from '#harness';

function ranges(list) {
	return {
		length: list.length,
		start: (i) => list[i][0],
		end: (i) => list[i][1]
	};
}

export default defineTest({
	spec: ['bind.media.time-ranges'],
	description: 'bind:buffered assigns a new array only when the ranges changed: a listed event with identical ranges assigns nothing, so readers are not notified (client and hydrate: media bindings are not rendered on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync, logs }) {
		const [video] = target.querySelectorAll('video');
		const fire = (type) => {
			video.dispatchEvent(new window.Event(type));
			flushSync();
		};
		Object.defineProperty(video, 'buffered', { get: () => ranges([[0, 2]]), configurable: true });
		fire('progress');
		const count = logs.length;
		assert.equal(logs.at(-1), '[{"start":0,"end":2}]');
		fire('progress');
		fire('timeupdate');
		assert.equal(logs.length, count);
		Object.defineProperty(video, 'buffered', { get: () => ranges([[0, 3]]), configurable: true });
		fire('progress');
		assert.equal(logs.length, count + 1);
		assert.equal(logs.at(-1), '[{"start":0,"end":3}]');
	}
});
