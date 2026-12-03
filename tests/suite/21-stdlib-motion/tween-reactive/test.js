import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.motion.tween.reactive"],
	description: "An effect reading current and target of a Tween re-runs when they change",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert, raf, flushSync }) {
		const tw = new module.Tween(0, { duration: 100 });
		const log = [];
		const destroy = module.watch(() => tw.current + '/' + tw.target, (v) => log.push(v));
		try {
			flushSync();
			tw.set(10);
			flushSync();
			raf.tick(50);
			raf.tick(101);
			assert.deepEqual(log, ['0/0', '0/10', '5/10', '10/10']);
		} finally {
			destroy();
		}
	},
});
