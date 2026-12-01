import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.update.deep"],
	description: "Mutating a property of a state proxy passed as parameter, at any depth, calls update with the same object",
	kind: 'runtime',
	html: '<button>deep</button><button>push</button><div></div><p></p>',
	test({ target, assert, logs, flushSync }) {
		const [deep, push] = target.querySelectorAll('button');
		deep.click();
		flushSync();
		assert.deepEqual(logs, [['update', '{"deep":{"value":2}}']]);
		push.click();
		flushSync();
		assert.deepEqual(logs, [['update', '{"deep":{"value":2}}'], ['update', '{"list":[1,2,3]}']]);
	}
});
