import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.delegate.redispatch"],
	description: "Dispatching the same event object again runs the delegated handlers again",
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs, window }) {
		const event = new window.MouseEvent('click', { bubbles: true });
		const button = target.querySelector('button');
		button.dispatchEvent(event);
		button.dispatchEvent(event);
		assert.deepEqual(logs, ['button', 'outer', 'button', 'outer']);
	}
});
