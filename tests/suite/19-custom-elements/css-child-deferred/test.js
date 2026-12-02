import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.css-injected'],
	description: 'Ported from custom-elements-samples/deferred-nested-styles: the styles of a child component that a hosted instance creates after it was mounted are added to the shadow root of the host, not to the document head (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const before = document.head.querySelectorAll('style').length;
		const el = document.createElement('ce-t-css-child-deferred');
		document.body.append(el);
		for (let i = 0; i < 4; i++) await Promise.resolve();
		flushSync();
		const p = el.shadowRoot.querySelector('p');
		assert.ok(p);
		assert.ok(el.shadowRoot.querySelector('style'));
		assert.equal(getComputedStyle(p).color, 'rgb(255, 0, 0)');
		assert.equal(document.head.querySelectorAll('style').length, before);
		el.remove();
	}
});
