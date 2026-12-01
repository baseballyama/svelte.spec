import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.update.deep"],
	description: "Mutating a property of a state proxy passed as parameter, or held by a property of a plain object parameter, at any depth, calls update with the same object; state proxies held by an Array or a function parameter are not read",
	kind: 'runtime',
	html: '<button>deep</button><button>push</button><div></div><p></p><span></span><i></i>',
	test({ target, assert, logs, flushSync }) {
		const [deep, push] = target.querySelectorAll('button');
		deep.click();
		flushSync();
		assert.deepEqual(logs, [['update', 'DIV', '{"deep":{"value":2}}']]);
		push.click();
		flushSync();
		assert.deepEqual(logs, [['update', 'DIV', '{"deep":{"value":2}}'], ['update', 'P', '{"list":[1,2,3]}']]);
	}
});
