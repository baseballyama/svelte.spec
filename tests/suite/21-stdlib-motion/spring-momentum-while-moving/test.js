import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.motion.spring.momentum', 'lib.motion.spring.continue'],
	description:
		'set with preserveMomentum on a spring that is already moving keeps it on its trajectory at first, instead of turning it to the new target (client only: animation frames)',
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert, raf }) {
		const s = new module.Spring(0);
		s.set(100);
		for (const t of [16, 32, 48]) raf.tick(t);
		const before = s.current;
		assert.ok(before > 0);

		s.set(-100, { preserveMomentum: 1000 });
		raf.tick(64);
		assert.ok(s.current > before, `still moves away from the new target: ${before}, ${s.current}`);

		for (let t = 80; s.current !== -100; t += 16) {
			assert.ok(t < 60000, 'did not settle');
			raf.tick(t);
		}
	}
});
