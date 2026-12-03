import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.motion.spring.reactive"],
	description: "An effect reading current, target, stiffness, damping and precision re-runs when they change",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert, raf, flushSync }) {
		const s = new module.Spring(0);
		const log = [];
		const destroy = module.watch(() => [s.current, s.target, s.stiffness, s.damping, s.precision].join(' '), (v) => log.push(v));
		try {
			flushSync();
			assert.deepEqual(log, ['0 0 0.15 0.8 0.01']);
			s.stiffness = 0.5;
			flushSync();
			s.damping = 0.5;
			flushSync();
			s.precision = 1;
			flushSync();
			s.set(2);
			flushSync();
			assert.deepEqual(log, ['0 0 0.15 0.8 0.01', '0 0 0.5 0.8 0.01', '0 0 0.5 0.5 0.01', '0 0 0.5 0.5 1', '0 2 0.5 0.5 1']);
			raf.tick(16);
			assert.equal(log.length, 6);
			assert.equal(log[5], s.current + ' 2 0.5 0.5 1');
			s.set(2, { instant: true });
		} finally {
			destroy();
		}
	},
});
