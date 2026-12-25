import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.component.no-listener', 'event.component.prop'],
	description: 'A callback prop that the component calls from its own handler is called for an event on its element; a callback prop that the component does not call is not',
	kind: 'runtime',
	html: '<button>+</button><i>function</i>',
	modes: ['client', 'hydrate'],

	test({ target, assert, logs, window }) {
		target.querySelector('button').click();
		target.querySelector('i').dispatchEvent(new window.MouseEvent('click', { bubbles: true }));
		assert.deepEqual(logs, ['increment 1']);
	}
});
