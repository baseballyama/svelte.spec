import { defineTest } from '#harness';

export default defineTest({
	spec: ['render.syntax', 'render.callee-change', 'render.optional'],
	description: 'Computed member callees, optional chains and a nullish-coalescing callee render the snippet they evaluate to, and follow changes of the props they read (ported from runtime-runes/snippet-expressions)',
	kind: 'runtime',
	html: '<p><i>foo</i></p><p><i>foo</i></p><p><i>foo</i></p><p><i>foo</i></p><p><i>foo</i></p><p><i>foo</i></p><p><i>bar</i></p><p></p><button>toggle</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(
			target.innerHTML,
			'<p><i>bar</i></p><p><i>bar</i></p><p><i>foo</i></p><p><i>foo</i></p><p><i>foo</i></p><p><i>foo</i></p><p><i>foo</i></p><p><i>foo</i></p><button>toggle</button>'
		);
	}
});
