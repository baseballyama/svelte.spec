import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.delegate.current-target"],
	description: "currentTarget is the element whose delegated handler runs, and is restored afterwards",
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs, window }) {
		const event = new window.MouseEvent('click', { bubbles: true });
		target.querySelector('span').dispatchEvent(event);
		assert.deepEqual(logs, [['button', 'BUTTON', 'SPAN'], ['div', 'DIV', 'SPAN']]);
		assert.equal(event.currentTarget, null);
	}
});
