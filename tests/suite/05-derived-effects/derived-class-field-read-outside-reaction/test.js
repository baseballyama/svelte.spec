import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.class-field","derived.lazy.recompute"],
	description: "A derived re-evaluated by a read outside any reaction, whose new dependencies are derived fields created by that evaluation, is still re-evaluated by the template when those dependencies change (ported from runtime-runes/derived-read-outside-reaction)",
	kind: "runtime",
	html: "<button>+1</button><button>add number</button><p>1, 2, 3</p>",
	test({ assert, target, flushSync }) {
		const [b1, b2] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		b1.click();
		flushSync();
		assert.htmlEqual(p.innerHTML, '2, 4, 6');
		b2.click();
		flushSync();
		assert.htmlEqual(p.innerHTML, '2, 4, 6, 8');
		b1.click();
		flushSync();
		assert.htmlEqual(p.innerHTML, '3, 6, 9, 12');
	}
});
