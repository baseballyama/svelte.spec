import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.immutable.equality'],
	description: "In an immutable component, a binding that is mutated but never assigned has the value of its declaration, and a mutation does not update the template (all modes)",
	kind: 'runtime',
	html: '<p>1</p><p>1</p><button>mutate</button>',

	async test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>1</p><p>1</p><button>mutate</button>');
	}
});
