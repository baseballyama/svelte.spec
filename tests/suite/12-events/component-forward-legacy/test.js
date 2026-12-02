import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.component.forward', 'event.component.prop'],
	description: 'Legacy mode: on-prefixed attributes of a component are props, and a child spreading $$restProps onto an element forwards them as handlers; a String-valued on-prefixed prop is not set as an attribute on the client',
	kind: 'runtime',
	compileOptions: { runes: false },
	modes: ['client', 'hydrate'],
	html: '<button>x</button>',
	test({ target, assert, logs, window }) {
		const button = target.querySelector('button');
		button.click();
		button.dispatchEvent(new window.Event('ping'));
		assert.deepEqual(logs, ['click', 'ping']);
	}
});
