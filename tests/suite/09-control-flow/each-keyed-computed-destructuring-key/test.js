import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.context-pattern', 'each.keyed.order', 'each.keyed.value-update'],
	description: 'A destructuring context with computed property names can be used in the key expression of a keyed each block (svelte test each-keyed-computed-destructuring-key, sveltejs/svelte#18519)',
	kind: 'runtime',
	html: '<button>reverse</button><p>1: a1</p><p>2: a2</p><p>3: a3</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>reverse</button><p>3: a3</p><p>2: a2</p><p>1: a1</p>');
	}
});
