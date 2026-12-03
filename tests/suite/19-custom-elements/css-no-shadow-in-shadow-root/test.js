import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.css-injected'],
	description: 'A host without a shadow root rendered inside the shadow root of another host adds its style sheet to that enclosing shadow root (the root node of its anchor), not to the document head (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const before = document.head.querySelectorAll('style').length;
		const outer = document.createElement('ce-t-css-outer-root');
		document.body.append(outer);
		await Promise.resolve();
		flushSync();
		await Promise.resolve();
		flushSync();
		const inner = outer.shadowRoot.querySelector('ce-t-css-inner-light');
		const p = inner.querySelector('p');
		assert.ok(p);
		assert.equal(outer.shadowRoot.querySelectorAll('style').length, 1);
		assert.equal(document.head.querySelectorAll('style').length, before);
		assert.equal(getComputedStyle(p).color, 'rgb(0, 0, 255)');
		outer.remove();
	}
});
