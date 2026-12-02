import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.render', 'each.keyed.reuse', 'each.keyed.insert', 'each.keyed.order', 'each.keyed.index', 'each.item.reactive', 'each.unkeyed.positional', 'each.unkeyed.grow', 'each.fallback', 'each.server'],
	description: 'In legacy mode, keyed and unkeyed each blocks render, insert, reorder, update mutated items and show the else fragment as in runes mode',
	kind: 'runtime',
	compileOptions: { runes: false },
	html: '<button>prepend</button><button>reverse</button><button>mutate</button><button>clear</button><p><span>0a</span><span>1b</span></p><p><span>0a</span><span>1b</span></p>',

	test({ target, assert, flushSync }) {
		const [prepend, reverse, mutate, clear] = target.querySelectorAll('button');
		const [keyed, unkeyed] = target.querySelectorAll('p');
		const [a, b] = keyed.children;

		prepend.click();
		flushSync();
		assert.htmlEqual(keyed.innerHTML, '<span>03</span><span>1a</span><span>2b</span>');
		assert.equal(keyed.children[1], a);
		assert.equal(keyed.children[2], b);
		assert.htmlEqual(unkeyed.innerHTML, '<span>03</span><span>1a</span><span>2b</span>');

		reverse.click();
		flushSync();
		assert.htmlEqual(keyed.innerHTML, '<span>0b</span><span>1a</span><span>23</span>');
		assert.equal(keyed.children[0], b);

		mutate.click();
		flushSync();
		assert.htmlEqual(keyed.innerHTML, '<span>0X</span><span>1a</span><span>23</span>');
		assert.htmlEqual(unkeyed.innerHTML, '<span>0X</span><span>1a</span><span>23</span>');

		clear.click();
		flushSync();
		assert.htmlEqual(keyed.innerHTML, '<i>none</i>');
		assert.htmlEqual(unkeyed.innerHTML, '');
	}
});
