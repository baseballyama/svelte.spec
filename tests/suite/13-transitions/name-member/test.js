import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.name.member'],
	description: 'A directive name with . or ?. refers to a property; a part that is not an identifier is a computed property name',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, logs }) {
		const [toggle] = target.querySelectorAll('button');
		toggle.click();
		flushSync();
		assert.deepEqual([...logs].sort(), ['my-fn', 't.a.b', 't.a.b']);
	}
});
