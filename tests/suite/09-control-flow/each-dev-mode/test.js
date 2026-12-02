import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.render', 'each.keyed.reuse', 'each.keyed.order', 'each.keyed.index', 'each.unkeyed.positional', 'each.unkeyed.shrink', 'each.fallback', 'each.server'],
	description: 'In development mode, keyed items are reused and reordered, unkeyed items are updated in place and removed from the end, and the else fragment is shown for an empty list',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<button>reverse</button><button>pop</button><button>clear</button><p><span>0a</span><span>1b</span><span>2c</span></p><p><span>0a</span><span>1b</span><span>2c</span></p>',

	test({ target, assert, flushSync }) {
		const [reverse, pop, clear] = target.querySelectorAll('button');
		const [keyed, unkeyed] = target.querySelectorAll('p');
		const k = [...keyed.children];
		const u = [...unkeyed.children];

		reverse.click();
		flushSync();
		assert.htmlEqual(keyed.innerHTML, '<span>0c</span><span>1b</span><span>2a</span>');
		assert.deepEqual([...keyed.children], [k[2], k[1], k[0]]);
		assert.htmlEqual(unkeyed.innerHTML, '<span>0c</span><span>1b</span><span>2a</span>');
		assert.deepEqual([...unkeyed.children], u);

		pop.click();
		flushSync();
		assert.htmlEqual(keyed.innerHTML, '<span>0c</span><span>1b</span>');
		assert.htmlEqual(unkeyed.innerHTML, '<span>0c</span><span>1b</span>');
		assert.deepEqual([...unkeyed.children], u.slice(0, 2));

		clear.click();
		flushSync();
		assert.htmlEqual(keyed.innerHTML, '<i>none</i>');
		assert.htmlEqual(unkeyed.innerHTML, '');
	}
});
