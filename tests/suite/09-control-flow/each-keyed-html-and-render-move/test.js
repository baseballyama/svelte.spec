import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.keyed.order', 'each.item.reactive'],
	description: 'Keyed items whose content is an html tag or a rendered snippet with several top-level nodes are moved as a whole when the list is reordered (svelte tests each-dynamic-html, each-updates-6, each-updates-7)',
	kind: 'runtime',
	html: '<button>reverse</button><button>move first to end</button><button>retag</button><section><div>1</div><div>2</div><div>3</div></section><ul><li>1</li><span>red</span><li>2</li><li>3</li></ul>',

	test({ target, assert, flushSync }) {
		const [reverse, move, retag] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('section');
		const [ul] = target.querySelectorAll('ul');

		retag.click();
		flushSync();
		assert.htmlEqual(p.innerHTML, '<em>1</em><em>2</em><em>3</em>');

		reverse.click();
		flushSync();
		assert.htmlEqual(p.innerHTML, '<em>3</em><em>2</em><em>1</em>');
		assert.htmlEqual(ul.innerHTML, '<li>3</li><li>2</li><li>1</li><span>red</span>');

		for (let i = 0; i < 3; i++) {
			move.click();
			flushSync();
		}
		assert.htmlEqual(p.innerHTML, '<em>3</em><em>2</em><em>1</em>');
		assert.htmlEqual(ul.innerHTML, '<li>3</li><li>2</li><li>1</li><span>red</span>');
	}
});
