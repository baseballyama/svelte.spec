import { defineTest } from '#harness';

export default defineTest({
	spec: ['host.value'],
	description: 'A custom element whose only use of its props is $host() at the top level gets its host element (proposed expected failure: the reference omits the props parameter and throws a ReferenceError; client only: custom elements are created only in the browser)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ target, assert, tick, logs }) {
		await tick();
		const element = target.querySelector('x-props-host-only');
		assert.htmlEqual(element.shadowRoot.innerHTML, '<p>content</p>');
		assert.deepEqual(logs, ['x-props-host-only']);
	}
});
