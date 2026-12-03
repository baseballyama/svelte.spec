import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.context-pattern', 'each.keyed.order', 'each.keyed.reuse', 'each.keyed.value-update'],
	description: 'A destructuring context with computed property names can be used in the key expression of a keyed each block: reordering moves the items, and an element replaced by a new object with the same key updates the reused item (svelte test each-keyed-computed-destructuring-key, sveltejs/svelte#18519)',
	kind: 'runtime',
	html: '<button>reverse</button><button>replace</button><p>1: a1</p><p>2: a2</p><p>3: a3</p>',

	test({ target, assert, flushSync }) {
		const [reverse, replace] = target.querySelectorAll('button');
		const before = [...target.querySelectorAll('p')];
		reverse.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>reverse</button><button>replace</button><p>3: a3</p><p>2: a2</p><p>1: a1</p>');
		assert.deepEqual([...target.querySelectorAll('p')], before.toReversed());

		replace.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>reverse</button><button>replace</button><p>30: a3</p><p>2: a2</p><p>1: a1</p>');
		assert.equal(target.querySelector('p'), before[2], 'the item with key a3 is reused and shows the new value');
	}
});
