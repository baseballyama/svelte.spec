import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.dispatcher.dispatch', 'legacy.on.forward', 'legacy.on.component'],
	description: 'Component listeners on a component that forwards a DOM event from its element, whose handlers dispatch component events see the current value of a prop after it changed (ported from runtime-legacy/component-event-not-stale)',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		const [one, two, inc] = target.querySelectorAll('button');
		one.click();
		two.click();
		inc.click();
		flushSync();
		one.click();
		two.click();
		assert.deepEqual(logs, [1, 1, 2, 2]);
	}
});
