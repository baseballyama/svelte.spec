import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.forward', 'legacy.on.forward-component', 'legacy.dispatcher.dispatch'],
	description: 'A listener of a forwarded DOM event is called with the element as this value, and one of a forwarded component event with the exports of the dispatching component (ported from runtime-legacy/component-events-this)',
	kind: 'runtime',
	test({ target, assert, logs }) {
		const [widget, inner] = target.querySelectorAll('button');
		widget.click();
		inner.click();
		assert.deepEqual(logs, [['foo', 'BUTTON'], ['bar', true]]);
	}
});
