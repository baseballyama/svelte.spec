import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.render', 'each.keyed.reuse', 'each.keyed.order', 'each.keyed.remove', 'each.unkeyed.positional', 'each.unkeyed.shrink', 'each.server'],
	description: 'A list of 1000 elements is rendered in order, reversed (keyed items keep their nodes) and filtered',
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const [reverse, odd] = target.querySelectorAll('button');
		const [ul, ol] = target.querySelectorAll('ul, ol');
		const text = (el) => [...el.children].map((li) => li.textContent).join(',');
		const expected = (list) => list.join(',');
		const range = Array.from({ length: 1000 }, (_, i) => i);
		assert.equal(text(ul), expected(range));
		assert.equal(text(ol), expected(range));
		const nodes = [...ul.children];

		reverse.click();
		flushSync();
		assert.equal(text(ul), expected(range.slice().reverse()));
		assert.equal(text(ol), expected(range.slice().reverse()));
		assert.equal(ul.children[0], nodes[999]);
		assert.equal(ul.children[999], nodes[0]);

		odd.click();
		flushSync();
		const odds = range.slice().reverse().filter((n) => n % 2);
		assert.equal(text(ul), expected(odds));
		assert.equal(text(ol), expected(odds));
		assert.equal(ul.children.length, 500);
		assert.equal(ul.children[0], nodes[999]);
	}
});
