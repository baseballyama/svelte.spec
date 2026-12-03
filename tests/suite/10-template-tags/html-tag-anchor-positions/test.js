import { defineTest } from '#harness';

export default defineTest({
	spec: ['html-tag.siblings', 'html-tag.update'],
	description: 'An HTML tag that is the first or last child of an element next to a block, or between other nodes, keeps its position when its value changes and when the neighbouring block appears (ported from runtime-legacy/raw-anchor-first-child, raw-anchor-last-child, raw-anchor-next-sibling, raw-anchor-previous-sibling, raw-anchor-next-previous-sibling)',
	kind: 'runtime',
	html: '<button>change</button><button>maybe</button><div><span>foo</span></div><div><span>foo</span></div><div>before<br><span>foo</span><br>after</div><div>before<br><span>foo</span></div>',

	test({ target, assert, flushSync }) {
		const [change, maybe] = target.querySelectorAll('button');
		change.click();
		flushSync();
		assert.htmlEqual(
			target.innerHTML,
			'<button>change</button><button>maybe</button><div><span>bar</span></div><div><span>bar</span></div><div>before<br><span>bar</span><br>after</div><div>before<br><span>bar</span></div>'
		);
		maybe.click();
		flushSync();
		assert.htmlEqual(
			target.innerHTML,
			'<button>change</button><button>maybe</button><div><span>bar</span>after</div><div>before<span>bar</span></div><div>before<br><span>bar</span><br>after</div><div>before<br><span>bar</span>after</div>'
		);
	}
});
