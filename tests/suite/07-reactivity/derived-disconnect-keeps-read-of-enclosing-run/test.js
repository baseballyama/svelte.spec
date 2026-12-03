import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.inv.no-lost-updates', 'reactivity.get.tracks', 'reactivity.derived.memo'],
	description: 'A derived that the running effect has read stays connected when a derived that the effect reads afterwards stops depending on it, so a later write re-runs the effect (expected failure: the reference disconnects it and loses the update). The reference hides this defect when earlier tests in the same process left batches behind (07-reactivity/nested-flush-later-derived-memo), so the test first checks that a write to a source that a derived no longer reads does not re-evaluate it, which fails in that state; the test therefore fails on the reference whatever ran before it. Development mode, where no test of the suite is known to leave batches behind. Client only: hydration creates the same effects as a mount, and the expected-failure entry is recorded for the client mode',
	kind: 'runtime',
	compileOptions: { dev: true },
	modes: ['client'],
	test({ target, assert, flushSync, logs }) {
		const [c, x, useB, a] = target.querySelectorAll('button');
		// the check
		useB.click();
		flushSync();
		logs.length = 0;
		a.click();
		flushSync();
		assert.deepEqual(logs.splice(0), [], 'a write to a dropped dependency does not re-evaluate the derived');
		// the scenario
		c.click();
		flushSync();
		assert.deepEqual(logs, ['d 0', 'e 0']);
		x.click();
		flushSync();
		assert.deepEqual(logs, ['d 0', 'e 0', 'd 1', 'e 0']);
	}
});
