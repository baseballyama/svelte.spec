import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.placement', 'legacy.slot-attr.early.static', 'legacy.slot-attr.rendered'],
	description: 'When a custom element inside a component element is the nearest owner, a slot attribute with an expression value in it is accepted and is an ordinary, updating attribute',
	kind: 'runtime',
	html: '<div><my-el><span slot="a">x</span></my-el></div><p>fallback</p><button>b</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div><my-el><span slot="b">x</span></my-el></div><p>fallback</p><button>b</button>');
	}
});
