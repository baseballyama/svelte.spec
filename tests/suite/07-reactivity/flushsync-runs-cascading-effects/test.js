import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.cascade', 'batch.inv.flush-completeness'],
	description: 'Writes made by effects during a flush are flushed by the same flushSync() call before it returns',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>go</button><p>0 0 1</p>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '1 2 3');
	}
});
