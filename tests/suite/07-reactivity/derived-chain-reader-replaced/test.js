import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.inv.no-lost-updates', 'reactivity.get.tracks'],
	description: 'When the only reader of a chain of deriveds is destroyed and a new reader reads the chain, a later write to the source re-runs the new reader (ported from the signals test "deriveds update upon reconnection #3")',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const [replace, a] = target.querySelectorAll('button');
		logs.length = 0;
		flushSync(() => replace.click());
		flushSync(() => a.click());
		assert.htmlEqual(target.querySelector('p').innerHTML, 'true');
		assert.deepEqual(logs, ['render 1', 'render 1']);
	}
});
