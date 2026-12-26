import { defineTest } from '#harness';

export default defineTest({
	spec: ['if.test-reevaluation'],
	description: 'State that a test reads inside untrack does not make the test be evaluated again; when the block runs for another reason, whether a test whose tracked state is unchanged is evaluated again is not asserted, but the content follows the value of its last evaluation',
	kind: 'runtime',
	html: '<button>a</button><button>b</button><output>A</output>',

	test({ target, assert, flushSync, logs }) {
		const [a, b] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		a.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, 'C');
		assert.deepEqual(logs, ['b']);

		b.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, 'C');
		assert.deepEqual(logs, ['b']);

		a.click();
		flushSync();
		assert.ok(logs.length === 1 || logs.length === 2);
		assert.htmlEqual(output.innerHTML, logs.length === 1 ? 'C' : 'B');
	}
});
