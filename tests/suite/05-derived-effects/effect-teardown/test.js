import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.teardown.rerun","effect.teardown.destroy"],
	description: "A function returned by an effect is called immediately before the effect re-runs and when the effect is destroyed",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		const [inc, hide] = target.querySelectorAll('button');
		inc.click();
		flushSync();
		hide.click();
		flushSync();
		inc.click();
		flushSync();
		assert.deepEqual(logs, ['effect 0', 'teardown 0', 'effect 1', 'teardown 1']);
	}
});
