import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.multiple"],
	description: "Several use: directives on one element, including two with the same name, are applied independently",
	kind: 'runtime',
	html: '<button>hide</button><div></div>',
	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['a', 1], 'b', ['a', 2], ['destroy a', 1], ['destroy a', 2]]);
	}
});
