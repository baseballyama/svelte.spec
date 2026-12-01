import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.css-injected'],
	description: 'A hosted instance adds the style sheet of the component to the shadow root of its host, once per shadow root, and not to the document head (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true, css: 'external' },

	async test({ assert, flushSync }) {
		const a = document.createElement('ce-t-css-shadow');
		const b = document.createElement('ce-t-css-shadow');
		document.body.append(a, b);
		await Promise.resolve();
		flushSync();
		for (const el of [a, b]) {
			const styles = el.shadowRoot.querySelectorAll('style');
			assert.equal(styles.length, 1);
			assert.match(styles[0].textContent, /color: ?red/);
		}
		assert.equal(document.head.querySelectorAll('style').length, 0);
		a.remove();
		b.remove();
	}
});
