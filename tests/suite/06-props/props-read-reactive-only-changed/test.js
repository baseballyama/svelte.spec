import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.read.reactive'],
	description: 'An effect that reads a prop re-runs in the instances whose prop value changed, in tree order. Whether the effect of an instance whose attribute expression depends on the changed state but yields an equal value re-runs is not asserted (15-components does not require attribute expressions to be memoized). Ported from runtime-runes/props-derived-2; no server mode: effects do not run on the server',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>select 1</button><p>active</p><p>inactive</p><p>inactive</p>',

	test({ target, assert, flushSync, logs }) {
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>select 1</button><p>inactive</p><p>active</p><p>inactive</p>');
		assert.deepEqual(logs.slice(0, 2), [['active changed', false], ['active changed', true]]);
		// the third instance (false -> false) may or may not re-run
		assert.ok(logs.length === 2 || (logs.length === 3 && logs[2][0] === 'active changed' && logs[2][1] === false));
	}
});
