import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.destructure', 'derived.destructure.iterable'],
	description: 'An array pattern of a derived declarator iterates a primitive string, as ECMAScript destructuring does',
	kind: 'runtime',
	html: '<button>update</button><p>x.y</p>',

	test({ assert, target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>update</button><p>a.b</p>');
	}
});
