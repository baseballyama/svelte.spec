import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.mutation.notify'],
	description: 'Mutating a prop that is bound, through the bound prop of a component in between, to a store subscription sets the store',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<button>0</button><p>0</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>2</button><p>2</p>');
	}
});
