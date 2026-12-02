import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.read.reactive'],
	description: 'An effect that reads a prop re-runs only in the instances whose prop value changed (ported from runtime-runes/props-derived-2; no server mode: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>select 1</button><p>active</p><p>inactive</p><p>inactive</p>',

	test({ target, assert, flushSync, logs }) {
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>select 1</button><p>inactive</p><p>active</p><p>inactive</p>');
		assert.deepEqual(logs, [['active changed', false], ['active changed', true]]);
	}
});
