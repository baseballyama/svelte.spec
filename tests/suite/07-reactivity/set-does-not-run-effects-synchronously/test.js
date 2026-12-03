import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.set.schedules', 'reactivity.inv.batching'],
	description: 'A write schedules dependent effects without running them; the DOM is unchanged until the flush',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		const [button] = target.querySelectorAll('button');
		logs.length = 0;
		button.click();
		assert.deepEqual(logs, ['after write']);
		assert.htmlEqual(target.querySelector('p').innerHTML, '0');
		flushSync();
		assert.deepEqual(logs, ['after write', 'pre 1', 'effect 1']);
		assert.htmlEqual(target.querySelector('p').innerHTML, '1');
	}
});
