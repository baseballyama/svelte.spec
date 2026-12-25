import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.lifecycle.unknown-attributes', 'ce.lifecycle.attributes'],
	description: 'An attribute named constructor is passed as a prop when the instance is created (client only: about a custom element that the test creates)',
	kind: 'runtime',
	modes: ['client'],
	async test({ target, assert, tick, window }) {
		const el = window.document.createElement('ce-t-attr-constructor');
		el.setAttribute('constructor', 'x');
		el.setAttribute('data-q', 'z');
		target.appendChild(el);
		await tick();
		assert.equal(el.shadowRoot.textContent, 'constructor,data-q');
	}
});
