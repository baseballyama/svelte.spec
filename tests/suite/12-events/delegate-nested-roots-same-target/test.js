import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.delegate.shadow-root', 'event.delegate.path-order'],
	description: 'Two components mounted into the same ShadowRoot: each handler runs once, and unmounting one of them leaves the delegation listener that the other needs, also for an event that is not composed (client only: the test mounts components)',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client'],
	test({ target, assert, logs, window, instance, flushSync }) {
		const root = target.querySelector('div').attachShadow({ mode: 'open' });
		const first = instance.add(root);
		const second = instance.add(root);
		flushSync();
		const button = root.querySelectorAll('button')[1];
		button.dispatchEvent(new window.Event('click', { bubbles: true }));
		assert.deepEqual(logs, ['click']);
		first();
		flushSync();
		button.dispatchEvent(new window.Event('click', { bubbles: true }));
		assert.deepEqual(logs, ['click', 'click']);
		second();
	}
});
