import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.css-injected'],
	description: 'The styles of child components rendered by a hosted instance, including a child first rendered by an each block filled after mount, are added to the shadow root of the host, not to the document head (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const before = document.head.querySelectorAll('style').length;
		const el = document.createElement('ce-t-css-child');
		document.body.append(el);
		await Promise.resolve();
		flushSync();
		flushSync();
		assert.htmlEqual(
			el.shadowRoot.querySelector('span').outerHTML + el.shadowRoot.querySelector('b').outerHTML,
			'<span class="inner">direct</span><b class="deferred">x</b>'
		);
		assert.equal(getComputedStyle(el.shadowRoot.querySelector('span')).color, 'rgb(0, 0, 255)');
		assert.equal(getComputedStyle(el.shadowRoot.querySelector('b')).color, 'rgb(0, 128, 0)');
		assert.equal(document.head.querySelectorAll('style').length, before);
		el.remove();
	}
});
