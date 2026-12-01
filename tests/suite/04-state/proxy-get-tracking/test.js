import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.get-tracking", "state.proxy.set-notify"],
	description: "Reactions depend on the properties they read, not on the whole object",
	kind: 'runtime',
	html: '<button>a</button><button>b</button><p>0</p>',

	test({ target, assert, flushSync, logs }) {
		const [a, b] = target.querySelectorAll('button');
		b.click();
		flushSync();
		assert.deepEqual(logs, ['a 0']);
		assert.htmlEqual(target.querySelector('p').innerHTML, '1');

		a.click();
		flushSync();
		assert.deepEqual(logs, ['a 0', 'a 1']);
	}
});
