import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.delegate.disabled"],
	description: "The delegated handler of a disabled element does not run for events from its descendants",
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs, window }) {
		target.querySelector('span').dispatchEvent(new window.MouseEvent('click', { bubbles: true }));
		assert.deepEqual(logs, ['div']);
		logs.length = 0;
		target.querySelector('button').dispatchEvent(new window.MouseEvent('click', { bubbles: true }));
		assert.deepEqual(logs, ['button', 'div']);
	}
});
