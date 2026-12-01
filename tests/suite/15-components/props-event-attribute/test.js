import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.component.prop', 'component.props.names'],
	description: 'An attribute named like an event handler (onclick) on a component is an ordinary prop: no event listener is added anywhere',
	kind: 'runtime',
	html: '<button>function onmouseover</button>',

	test({ target, assert, logs }) {
		const button = target.querySelector('button');
		button.dispatchEvent(new window.MouseEvent('mouseover', { bubbles: true }));
		button.click();
		assert.deepEqual(logs, ['from child']);
	}
});
