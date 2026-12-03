import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.mutation.notify', 'bindable.bound.write'],
	description: 'When the parent is in runes mode and binds with a function binding, mutating the bound prop does not call the setter; reassigning it does (no server mode: the test clicks buttons)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>mutate</button><button>reassign</button><p>0</p>',

	test({ target, assert, flushSync, logs }) {
		const [mutate, reassign] = target.querySelectorAll('button');
		mutate.click();
		flushSync();
		assert.deepEqual(logs, []);
		assert.equal(target.querySelector('p').textContent, '0');
		reassign.click();
		flushSync();
		assert.deepEqual(logs, [['setter', 2]]);
		assert.equal(target.querySelector('p').textContent, '2');
	}
});
