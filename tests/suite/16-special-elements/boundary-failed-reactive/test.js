import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.failed'],
	description: 'The failed snippet is reactive: it updates when the state it reads changes (client only: the server has no transformError)',
	kind: 'runtime',
	modes: ['client'],
	html: '<button></button><div>0</div>',
	test({ target, flushSync, assert }) {
		flushSync(() => target.querySelector('button').click());
		assert.equal(target.querySelector('div').textContent, '1');
	}
});
