import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.owned.proxy'],
	description: 'The property sources of a state proxy, and the sources of a svelte/reactivity instance, created while a derived is evaluated are owned by that evaluation: mutating them there does not throw state_unsafe_mutation',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<p>16 2</p><button>x</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '17 3');
	}
});
