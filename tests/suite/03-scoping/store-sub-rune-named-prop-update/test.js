import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.rune-name-declared', 'store.sub.update-expression'],
	description: 'In runes mode, $state++ updates the store when state is a store declared by a prop or at the top level',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<button>0</button><p>0</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><p>1</p>');
	}
});
