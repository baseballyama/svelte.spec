import { defineTest } from '#harness';

export default defineTest({
	spec: ['host.value'],
	description: 'In a custom element without a shadow root (shadow: "none"), $host() returns the host element, while the instance script runs and in the template (client only: custom elements are created and upgraded only in the browser)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ target, assert, tick, logs }) {
		await tick();
		const element = target.querySelector('x-props-host-noshadow');
		assert.equal(element.shadowRoot, null);
		assert.htmlEqual(element.innerHTML, '<p>x-props-host-noshadow</p>');
		assert.deepEqual(logs, [['script', 'x-props-host-noshadow']]);
	}
});
