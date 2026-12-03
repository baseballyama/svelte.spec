import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.window.dpr'],
	description: 'A change event of the resolution media query after which window.devicePixelRatio equals the stored ratio does not re-run the readers of devicePixelRatio.current; the query of the same ratio is still watched afterwards (client only: on the server the module does not run in a browser)',
	kind: 'runtime',
	modes: ['client'],

	test({ module: m, assert, window, flushSync }) {
		const r = window.devicePixelRatio;
		const log = [];
		const stop = m.watch(log, () => m.w.devicePixelRatio.current);
		flushSync();
		assert.deepEqual(log, [r]);
		// dispatch on the newest list only: the stub's set() would also reach the list that the
		// handler creates for the same query while it dispatches, and loop forever
		const fire = (q) => {
			const list = window.__specMedia.lists.filter((l) => l.media === q).at(-1);
			list.dispatchEvent(new window.Event('change'));
		};
		// devicePixelRatio is a module singleton shared by the tests of a worker: change the ratio
		// and back once, so that the stored ratio is r whatever earlier tests left in it
		window.devicePixelRatio = r + 1;
		fire(`(resolution: ${r}dppx)`);
		flushSync();
		window.devicePixelRatio = r;
		fire(`(resolution: ${r + 1}dppx)`);
		flushSync();
		log.length = 0;
		fire(`(resolution: ${r}dppx)`);
		flushSync();
		fire(`(resolution: ${r}dppx)`);
		flushSync();
		assert.deepEqual(log, []);
		window.devicePixelRatio = r + 1;
		fire(`(resolution: ${r}dppx)`);
		flushSync();
		assert.deepEqual(log, [r + 1]);
		window.devicePixelRatio = r;
		fire(`(resolution: ${r + 1}dppx)`);
		flushSync();
		assert.deepEqual(log, [r + 1, r]);
		stop();
	}
});
