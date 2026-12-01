import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.set.effects-may-write'],
	description: 'A write made by code that a template (render) effect runs directly, here a getter reached by member access in an expression tag, is allowed and is flushed',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<p>v 0 1</p><button>x</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, 'v 1 2');
	}
});
