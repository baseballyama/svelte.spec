import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.mediaquery.reactive'],
	description: 'A derived whose evaluation makes the media query list fire change after it read current keeps its value until the next change event (client only: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client'],
	test({ module, assert, window, flushSync }) {
		const q = '(min-width: 14px)';
		const log = [];
		const stop = module.run(log);
		flushSync();
		assert.deepEqual(log, [false]);
		window.__specMedia.set(q, true);
		flushSync();
		assert.deepEqual(log, [false, true]);
		window.__specMedia.set(q, false);
		stop();
	}
});
