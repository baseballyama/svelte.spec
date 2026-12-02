import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.keyed.order', 'each.keyed.reuse', 'each.keyed.insert', 'each.item.reactive'],
	description: 'Nested keyed each blocks reorder and update independently; an inner block moves with its outer item',
	kind: 'runtime',
	html: '<button>reverse groups</button><button>reverse items</button><button>push</button><div><p>1:<span>a</span><span>b</span></p><p>2:<span>c</span></p></div>',

	test({ target, assert, flushSync }) {
		const [rg, ri, push] = target.querySelectorAll('button');
		const [div] = target.querySelectorAll('div');
		const [p1, p2] = div.children;
		const [a, b] = p1.querySelectorAll('span');

		rg.click();
		flushSync();
		assert.htmlEqual(div.innerHTML, '<p>2:<span>c</span></p><p>1:<span>a</span><span>b</span></p>');
		assert.deepEqual([...div.children], [p2, p1]);

		ri.click();
		flushSync();
		assert.htmlEqual(div.innerHTML, '<p>2:<span>c</span></p><p>1:<span>b</span><span>a</span></p>');
		assert.deepEqual([...p1.querySelectorAll('span')], [b, a]);

		push.click();
		flushSync();
		assert.htmlEqual(div.innerHTML, '<p>2:<span>c</span><span>d</span></p><p>1:<span>b</span><span>a</span></p>');
	}
});
