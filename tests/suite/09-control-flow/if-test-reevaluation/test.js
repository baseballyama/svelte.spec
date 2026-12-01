import { defineTest } from '#harness';

export default defineTest({
	spec: ['if.test-reevaluation', 'if.test-order'],
	description: 'A test is evaluated when it has not been evaluated before or when state it read has changed; whether an unchanged test containing a call is evaluated again is not asserted',
	kind: 'runtime',
	html: '<button>a</button><button>b</button><output>A</output>',

	test({ target, assert, flushSync, logs }) {
		const [a, b] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.deepEqual(logs, ['a']);

		a.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, 'B');
		assert.deepEqual(logs.slice(1), ['a', 'b']);

		a.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, 'A');
		assert.deepEqual(logs.slice(3), ['a']);

		a.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, 'B');
		assert.equal(logs[4], 'a');
		const n = logs.length;
		assert.ok(n === 5 || (n === 6 && logs[5] === 'b'));

		b.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, 'C');
		assert.ok(logs.slice(n).includes('b'));
	}
});
