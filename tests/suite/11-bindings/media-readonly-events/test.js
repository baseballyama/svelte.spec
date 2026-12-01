import { defineTest } from '#harness';

function ranges(list) {
	return {
		length: list.length,
		start: (i) => list[i][0],
		end: (i) => list[i][1]
	};
}

export default defineTest({
	spec: ['bind.media.event-table', 'bind.media.time-ranges'],
	description: 'Read-only media bindings are updated on the events listed for them, with the current property values',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync }) {
		const [video] = target.querySelectorAll('video');
		const [output] = target.querySelectorAll('output');
		const state = () => JSON.parse(output.textContent);
		const define = (name, value) => Object.defineProperty(video, name, { value, configurable: true });
		const fire = (type) => {
			video.dispatchEvent(new window.Event(type));
			flushSync();
		};

		define('buffered', ranges([[0, 2]]));
		define('seekable', ranges([[0, 10]]));
		define('played', ranges([[1, 3]]));
		define('readyState', 4);
		fire('progress');
		assert.deepEqual(state().buffered, [{ start: 0, end: 2 }]);
		assert.deepEqual(state().seekable, []);
		fire('loadedmetadata');
		assert.deepEqual(state().seekable, [{ start: 0, end: 10 }]);
		assert.equal(state().readyState, 4);
		assert.deepEqual(state().played, []);

		define('seeking', true);
		fire('seeking');
		assert.equal(state().seeking, true);
		define('seeking', false);
		fire('seeked');
		assert.equal(state().seeking, false);

		define('ended', true);
		fire('ended');
		assert.equal(state().ended, true);
		define('ended', false);
		fire('timeupdate');
		assert.equal(state().ended, false);
		assert.deepEqual(state().played, [{ start: 1, end: 3 }]);

		let n = 0;
		for (const type of ['loadedmetadata', 'loadeddata', 'canplay', 'canplaythrough', 'playing', 'waiting', 'emptied']) {
			define('readyState', ++n);
			fire(type);
			assert.equal(state().readyState, n, type);
		}

		let end = 2;
		for (const type of ['loadedmetadata', 'progress', 'timeupdate', 'seeking']) {
			define('buffered', ranges([[0, ++end]]));
			fire(type);
			assert.deepEqual(state().buffered, [{ start: 0, end }], type);
		}
		define('buffered', ranges([[0, end]]));
		fire('play');
		define('buffered', ranges([[0, 99]]));
		fire('canplay');
		assert.deepEqual(state().buffered, [{ start: 0, end }]);
	}
});
