import { defineTest } from '#harness';

export default defineTest({
	spec: ['html-tag.siblings', 'html-tag.insert', 'html-tag.update'],
	description: 'HTML tags whose values are text are inserted between neighbouring text nodes and other HTML tags, and survive hydration and updates (ported from hydration/html-tag-hydration and hydration/raw-with-empty-line-at-top)',
	kind: 'runtime',
	html: '<p>1 2 3</p><div>before</div><br><span>a b c </span><div>after</div><button>change</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>1 2 3</p><div>before</div><br><span>x y </span><div>after</div><button>change</button>');
	}
});
