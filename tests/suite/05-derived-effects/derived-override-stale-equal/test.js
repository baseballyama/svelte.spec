import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.override', 'derived.override.stale'],
	description: 'Assigning to a dirty derived a value equal to its stale memoized value still overrides it (proposed expected failure: the reference compares with the stale value and discards the assignment)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>go</button><p>5</p>',
	test({ assert, target, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [5, 5]);
		assert.htmlEqual(target.innerHTML, '<button>go</button><p>5</p>');
	}
});
