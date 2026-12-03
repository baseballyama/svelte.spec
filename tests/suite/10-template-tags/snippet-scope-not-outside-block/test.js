import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.scope.not-outside'],
	description: 'A snippet declared in a block branch or inside another snippet is not visible outside it: the name resolves to the outer snippet or to a global',
	kind: 'runtime',
	html: '<button>toggle</button><i>if</i><b>nested</b><p>outer undefined undefined</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><b>nested</b><p>outer undefined undefined</p>');
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><i>if</i><b>nested</b><p>outer undefined undefined</p>');
	}
});
