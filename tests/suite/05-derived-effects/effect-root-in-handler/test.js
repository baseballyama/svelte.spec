import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.root"],
	description: "$effect.root can be called outside component initialization, for example in an event handler",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		const [start, inc, stopButton] = target.querySelectorAll('button');
		start.click();
		flushSync();
		inc.click();
		flushSync();
		stopButton.click();
		inc.click();
		flushSync();
		assert.deepEqual(logs, ['effect 0', 'effect 1']);
	}
});
