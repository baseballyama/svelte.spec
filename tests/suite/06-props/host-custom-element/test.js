import { defineTest } from '#harness';

export default defineTest({
	spec: ['host.value'],
	description: 'In a component instantiated as a custom element, $host() returns the host element (client only: custom elements are created and upgraded only in the browser)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ target, assert, flushSync, tick }) {
		await tick();
		const element = target.querySelector('x-props-host-stepper');
		const button = element.shadowRoot.querySelector('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').outerHTML, '<p>1 x-props-host-stepper</p>');
	}
});
