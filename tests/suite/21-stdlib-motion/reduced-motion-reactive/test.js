import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.motion.reduced.reactive"],
	description: "An effect that reads prefersReducedMotion.current re-runs when the media query list dispatches change",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert, window, flushSync }) {
		const q = '(prefers-reduced-motion: reduce)';
		const log = [];
		window.__specMedia.set(q, false);
		const destroy = module.watch(() => module.prefersReducedMotion.current, (v) => log.push(v));
		try {
			flushSync();
			assert.deepEqual(log, [false]);
			window.__specMedia.set(q, true);
			flushSync();
			assert.deepEqual(log, [false, true]);
			window.__specMedia.set(q, false);
			flushSync();
			assert.deepEqual(log, [false, true, false]);
		} finally {
			destroy();
			window.__specMedia.set(q, false);
		}
	},
});
