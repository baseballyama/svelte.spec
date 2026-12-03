import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.equality.strict'],
	description: 'BigInt values are compared with ===: writing an equal BigInt is not a change, incrementing one is (ported from the signals test "bigint states update correctly")',
	kind: 'runtime',
	html: '<button>same</button><button>inc</button><p>1</p>',
	test({ target, assert, flushSync, logs }) {
		const [same, inc] = target.querySelectorAll('button');
		same.click();
		flushSync();
		assert.deepEqual(logs, ['effect 1']);
		inc.click();
		flushSync();
		assert.deepEqual(logs, ['effect 1', 'effect 2']);
		assert.htmlEqual(target.querySelector('p').innerHTML, '2');
	}
});
