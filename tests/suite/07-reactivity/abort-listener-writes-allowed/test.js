import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.abort.listener-writes'],
	description: 'An abort listener of a derived run signal runs while no reaction is active: a state write in it does not throw state_unsafe_mutation and is flushed (client only: the abort signal of a derived run exists only on the client)',
	kind: 'runtime',
	modes: ['client'],
	html: '<p>0:0</p><button></button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '1:1');
	}
});
