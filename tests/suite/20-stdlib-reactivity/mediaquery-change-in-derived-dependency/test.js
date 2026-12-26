import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.mediaquery.reactive'],
	description: 'A derived that read a derived that read current, and whose evaluation then makes the media query list fire change, keeps its value; the derived that it read is evaluated again when it is next read (client only: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client'],
	test({ module, assert, window, flushSync }) {
		const q = '(min-width: 15px)';
		const log = [];
		const { stop, read } = module.run(log);
		flushSync();
		assert.deepEqual(log, ['inner', false]);
		assert.equal(read(), true);
		window.__specMedia.set(q, false);
		stop();
	}
});
