import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.keyed.order', 'each.keyed.reuse', 'each.keyed.insert', 'each.keyed.remove'],
	description: 'After each of a sequence of permutations, insertions and removals, the content of a keyed each block is in list order and surviving items keep their nodes (svelte tests each-block-keyed-random-permute, each-block-keyed-shift)',
	kind: 'runtime',
	html: '<button>next</button><p><span>a</span><span>b</span><span>c</span><span>d</span></p>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		const expected = ['dcba', 'badc', 'ca', 'ecfag', 'abcdefg', 'g', 'bga'];
		for (const list of expected) {
			const before = Object.fromEntries([...p.children].map((s) => [s.textContent, s]));
			button.click();
			flushSync();
			assert.equal([...p.children].map((s) => s.textContent).join(''), list);
			for (const s of p.children) {
				if (before[s.textContent]) assert.equal(s, before[s.textContent]);
			}
		}
	}
});
