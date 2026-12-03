import { defineTest } from '#harness';

export default defineTest({
	spec: ['untrack.inv.untracked', 'reactivity.inv.derived-value', 'reactivity.inv.no-lost-updates'],
	description: 'A disconnected chain of deriveds read inside untrack returns the current values and the read does not change which reactions later writes reach: when the template reads the chain again it shows and keeps updating the current value (ported from the signals test "untracked derived reads inside effects do not reconnect disconnected dependencies")',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const [show, two, trigger, three] = target.querySelectorAll('button');
		assert.htmlEqual(target.querySelector('p').innerHTML, '1');
		flushSync(() => show.click());
		flushSync(() => two.click());
		flushSync(() => trigger.click());
		assert.deepEqual(logs, ['seen 1 1', 'seen 2 2']);
		flushSync(() => show.click());
		assert.htmlEqual(target.querySelector('p').innerHTML, '2');
		flushSync(() => three.click());
		assert.htmlEqual(target.querySelector('p').innerHTML, '1');
	}
});
