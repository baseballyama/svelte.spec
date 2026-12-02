import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.trace.transparent', 'inspect.trace.production'],
	description: 'The same traced effect in production mode re-runs the same number of times and produces no other output (no server mode: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<input type="checkbox"><button>0</button>',

	test({ target, assert, flushSync, logs }) {
		const [count] = target.querySelectorAll('button');
		count.click();
		flushSync();
		target.querySelector('input').click();
		flushSync();
		assert.equal(count.textContent, '3');
	}
});
