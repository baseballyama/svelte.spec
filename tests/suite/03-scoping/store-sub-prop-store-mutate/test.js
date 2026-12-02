import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.mutate', 'store.sub.declared-store'],
	description: 'A member update on a store subscription whose store is a prop mutates the store value and calls set, in development mode',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<button>0</button><p>0</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><p>1</p>');
	}
});
