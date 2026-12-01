import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.element', 'legacy.on.handler-dynamic'],
	description: 'A handler expression whose value is null or undefined is ignored when the event is dispatched',
	kind: 'runtime',
	test({ target, assert, logs, flushSync }) {
		const [x, set] = target.querySelectorAll('button');
		x.click();
		assert.deepEqual(logs, []);
		set.click();
		flushSync();
		x.click();
		assert.deepEqual(logs, ['set']);
	}
});
