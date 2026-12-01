import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.destructure', 'derived.destructure.iterable'],
	description: 'An array pattern of a derived declarator iterates the value once, so all variables bound from a one-shot iterator receive consecutive values',
	kind: 'runtime',
	html: '<button>inc</button><p>1 2 3 1 2,3</p>',
	test({ assert, target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p>2 3 4 2 3,4</p>');
	}
});
