import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.component-once', 'legacy.on.forward-component'],
	description: 'A forwarding on: directive with the once modifier on a component forwards one event at most',
	kind: 'runtime',
	test({ target, assert, logs }) {
		const button = target.querySelector('button');
		button.click();
		button.click();
		assert.deepEqual(logs, ['ping']);
	}
});
