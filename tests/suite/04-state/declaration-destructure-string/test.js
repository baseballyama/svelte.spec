import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.decl.destructuring', 'state.decl.destructuring-assignment'],
	description: 'The array pattern of a state declaration, and a destructuring assignment to state variables, iterate a primitive string as ECMAScript destructuring does',
	kind: 'runtime',
	html: '<button>update</button><p>x.y</p>',

	test({ assert, target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>update</button><p>a.b</p>');
	}
});
