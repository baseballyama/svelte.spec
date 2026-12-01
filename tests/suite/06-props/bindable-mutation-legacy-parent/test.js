import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.mutation.notify'],
	description: 'Mutating a bound prop whose parent is a legacy-mode component calls the setter, so the parent updates',
	kind: 'runtime',
	html: '<button>0</button><p>0</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><p>1</p>');
	}
});
