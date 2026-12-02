import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.dollar.unchecked', 'scope.dollar.params-exempt', 'store.sub.scoped'],
	description: 'In legacy mode, a $-prefixed parameter or nested variable is a binding, not a store subscription, even next to a parameter that shadows the store',
	kind: 'runtime',
	compileOptions: { runes: false },
	html: '<p>2 x 1</p><button>x</button>',

	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['local']);
	}
});
