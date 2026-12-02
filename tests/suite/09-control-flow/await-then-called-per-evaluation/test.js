import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.thenable'],
	description: 'The then method of a thenable is called once each time the expression is evaluated, also when it evaluates to the same thenable again (client only: the count is read after updates)',
	kind: 'runtime',
	modes: ['client'],
	html: '<button>rerun</button><button>log</button><output><i>pending</i></output>',

	test({ target, assert, flushSync, logs }) {
		const [rerun, log] = target.querySelectorAll('button');
		log.click();
		rerun.click();
		flushSync();
		log.click();
		rerun.click();
		flushSync();
		log.click();
		assert.deepEqual(logs, [1, 2, 3]);
		assert.htmlEqual(target.querySelector('output').innerHTML, '<i>pending</i>');
	}
});
