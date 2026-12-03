import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.update', 'legacy.state.mutation'],
	description: 'In legacy mode mutating a property of the object passed as parameter invalidates it and calls update with the same object; reassigning an unchanged primitive does not invalidate it, so update is not called (legacy assignment equality, not use.update.comparison)',
	kind: 'runtime',
	html: '<button>mutate</button><button>same</button><div></div><p></p>',
	test({ target, assert, logs, flushSync }) {
		const [mutate, same] = target.querySelectorAll('button');
		mutate.click();
		flushSync();
		assert.deepEqual(logs, [['update', 'DIV', '{"size":2}']]);
		same.click();
		flushSync();
		assert.deepEqual(logs, [['update', 'DIV', '{"size":2}']]);
	}
});
