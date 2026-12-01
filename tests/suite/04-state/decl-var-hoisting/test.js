import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.decl.var-hoisting', 'state.decl.read', 'state.decl.write'],
	description: 'A var state variable read before its declaration evaluates to undefined, and is reactive afterwards, also through a function created before the declaration and inside a function',
	kind: 'runtime',
	html: '<button>10</button><p>10</p>',

	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, [['undefined', undefined, undefined], [10, 10], 0, 1]);

		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>11</button><p>11</p>');
	}
});
