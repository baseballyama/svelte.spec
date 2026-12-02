import { defineTest } from '#harness';

export default defineTest({
	spec: ['host.value', 'host.early.placement'],
	description: '$host() returns the custom element while the instance script runs, in effects and in template expressions (client only: custom elements are created only in the browser)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ target, assert, tick, flushSync, logs }) {
		await tick();
		flushSync();
		const element = target.querySelector('x-props-host-template');
		assert.htmlEqual(element.shadowRoot.innerHTML, '<p>x-props-host-template</p>');
		assert.deepEqual(logs, [
			['script', 'x-props-host-template'],
			['effect', 'x-props-host-template']
		]);
	}
});
