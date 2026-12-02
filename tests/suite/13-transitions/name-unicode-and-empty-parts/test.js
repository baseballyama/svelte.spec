import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.name.member', 'transition.syntax'],
	description: 'A name whose first part is a non-ASCII identifier is an identifier reference; non-ASCII or hyphenated parts are computed property accesses; parts after an empty part are ignored',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button')?.click();
		flushSync();
		assert.deepEqual([...logs].sort(), ['fadé', 't', 't', 't.$_9', 't.a-b.c', 't.ünï'].sort());
	}
});
