import { defineTest } from '#harness';

export default defineTest({
	spec: ['key.change', 'key.same'],
	description: 'Key blocks inside the items of a keyed each block recreate the content of their own item only, and are kept when the items are reordered',
	kind: 'runtime',
	html: '<button>first</button><button>reverse</button><p><span>1:0</span><span>2:0</span></p>',

	test({ target, assert, flushSync }) {
		const [first, reverse] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		const [a, b] = p.children;

		first.click();
		flushSync();
		assert.htmlEqual(p.innerHTML, '<span>1:1</span><span>2:0</span>');
		assert.notEqual(p.children[0], a);
		assert.equal(p.children[1], b);

		const a2 = p.children[0];
		reverse.click();
		flushSync();
		assert.htmlEqual(p.innerHTML, '<span>2:0</span><span>1:1</span>');
		assert.deepEqual([...p.children], [b, a2]);
	}
});
