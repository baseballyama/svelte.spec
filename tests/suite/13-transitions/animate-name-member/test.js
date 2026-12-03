import { defineTest } from '#harness';

// extends svelte/tests/runtime-runes/samples/directives-with-member-access (which only checks that the code compiles)
export default defineTest({
	spec: ['animate.syntax', 'transition.name.member', 'animate.run'],
	description: 'An animate directive whose name is a member path (a.b, a.b.c-d with a computed part, a?.b) calls the function at that path of a $derived object, evaluated again for each animation',
	kind: 'runtime',
	html: '<button>reverse</button><button>switch</button><ul><li>1</li><li>2</li></ul><ul><li>1</li><li>2</li></ul><ul><li>1</li><li>2</li></ul>',

	test({ target, assert, flushSync, logs, window }) {
		const original = window.Element.prototype.getBoundingClientRect;
		// jsdom has no layout: the rectangle of a list item is derived from its position in its parent
		window.Element.prototype.getBoundingClientRect = function () {
			const index = Array.prototype.indexOf.call(this.parentNode?.children ?? [], this);
			const top = index * 10;
			return /** @type {DOMRect} */ ({ top, bottom: top + 10, left: 0, right: 100, x: 0, y: top, width: 100, height: 10 });
		};

		try {
			const [reverse, change] = target.querySelectorAll('button');
			reverse.click();
			flushSync();
			assert.deepEqual([...logs].sort(), ['one.b 1', 'one.b 1', 'one.b 2', 'one.b 2', 'one.c.c-d 1', 'one.c.c-d 2']);

			logs.length = 0;
			change.click();
			flushSync();
			assert.deepEqual(logs, []);
			reverse.click();
			flushSync();
			assert.deepEqual([...logs].sort(), ['two.b 1', 'two.b 1', 'two.b 2', 'two.b 2', 'two.c.c-d 1', 'two.c.c-d 2']);
		} finally {
			window.Element.prototype.getBoundingClientRect = original;
		}
	}
});
