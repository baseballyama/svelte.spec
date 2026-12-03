import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.transition.computed-at-call", "lib.transition.slide.css"],
	description: "Nested intros with slide: when the transition function of the outer element is called, the nested elements do not yet have the starting styles of their own slide intros, so the outer one measures them at their natural size; those styles are applied by the end of the flush (ported from runtime-browser/transition-nested-measure, #18421; jsdom has no layout, so the outer function records the inline styles it would measure)",
	html: "<button>toggle</button>",
	kind: "runtime",
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['', '']]);
		for (const c of ['level-1', 'level-0']) {
			const style = target.querySelector('.' + c).style;
			assert.equal(style.overflow, 'hidden', c + ' has the starting styles of its intro');
			assert.equal(style.opacity, '0', c);
		}
	},
});
