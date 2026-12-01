import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.update.tracked", "use.update.comparison"],
	description: "State read synchronously by update is tracked: a change re-evaluates the parameter and calls update again for an object value, but not for an unchanged primitive value",
	kind: 'runtime',
	html: '<button>n</button><button>other</button><p></p><i></i>',
	test({ target, assert, logs, flushSync }) {
		const [n, other] = target.querySelectorAll('button');
		other.click();
		flushSync();
		assert.deepEqual(logs, []);
		n.click();
		flushSync();
		assert.deepEqual(logs, [['update', 'P', '{"n":2}', 1], ['update', 'I', '2', 1]]);
		other.click();
		flushSync();
		assert.deepEqual(logs.slice(2), [['update', 'P', '{"n":2}', 2]]);
		other.click();
		flushSync();
		assert.deepEqual(logs.slice(3), [['update', 'P', '{"n":2}', 3]]);
	}
});
