import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.spread.handler","event.spread.delegated"],
	description: "Spread properties starting with on are event handlers: delegated types are delegated, others use listeners on the element",
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<section><p><span>x</span></p></section>',
	test({ target, assert, logs, window }) {
		const span = target.querySelector('span');
		span.click();
		span.dispatchEvent(new window.Event('ping', { bubbles: true }));
		span.dispatchEvent(new window.KeyboardEvent('keydown', { bubbles: true }));
		assert.deepEqual(logs, ['native click', 'spread click', 'spread ping', 'native ping', ['spread keydown capture', 1]]);
		assert.equal(target.querySelector('p').attributes.length, 0);
	}
});
