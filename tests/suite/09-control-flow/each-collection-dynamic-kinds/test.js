import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.collection.array', 'each.collection.iterable', 'each.collection.array-like', 'each.unkeyed.grow', 'each.unkeyed.positional'],
	description: 'When the collection changes between an array, a Set, a generator, a string and an array-like, and grows, the items are the elements of the new collection',
	kind: 'runtime',
	html: '<button>more</button><button>set</button><button>generator</button><button>string</button><button>array-like</button><p><span>0a0</span><span>1a1</span></p>',

	test({ target, assert, flushSync }) {
		const [more, set, generator, string, arrayLike] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		const step = (button, html) => {
			button.click();
			flushSync();
			assert.htmlEqual(p.innerHTML, html);
		};
		step(more, '<span>0a0</span><span>1a1</span><span>2a2</span>');
		step(set, '<span>0s0</span><span>1s1</span><span>2s2</span>');
		step(generator, '<span>0g0</span><span>1g1</span><span>2g2</span>');
		step(more, '<span>0g0</span><span>1g1</span><span>2g2</span><span>3g3</span>');
		step(string, '<span>0x</span><span>1y</span><span>2z</span>');
		step(arrayLike, '<span>0l0</span><span>1l1</span><span>2l2</span><span>3</span>');
	}
});
