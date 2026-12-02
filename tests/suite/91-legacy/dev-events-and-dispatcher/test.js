import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.element', 'legacy.on.modifier.once', 'legacy.on.forward', 'legacy.dispatcher.dispatch'],
	description: 'In development mode, on: directives with modifiers, forwarding (each of two forwarding directives forwards the event) and createEventDispatcher behave as in production mode',
	kind: 'runtime',
	compileOptions: { dev: true },
	test({ target, assert, logs, window }) {
		const [button, link] = target.querySelectorAll('button, a');
		button.click();
		button.click();
		link.dispatchEvent(new window.MouseEvent('click', { bubbles: true, cancelable: true }));
		assert.deepEqual(logs, [['ping', 1], ['click', true], ['click', true]]);
	}
});
