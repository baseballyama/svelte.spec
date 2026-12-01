import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.delegate.bubbles-only"],
	description: "A delegated handler does not run for an event that does not bubble",
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs, window }) {
		const button = target.querySelector('button');
		button.dispatchEvent(new window.MouseEvent('click'));
		assert.deepEqual(logs, []);
		button.dispatchEvent(new window.MouseEvent('click', { bubbles: true }));
		assert.deepEqual(logs, ['click']);
	}
});
