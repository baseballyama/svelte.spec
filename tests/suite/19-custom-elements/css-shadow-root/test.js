import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.css-injected'],
	description: 'A hosted instance adds the style sheet of the component to the shadow root of its host, once per shadow root, and not to the document head (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true, css: 'external' },

	async test({ assert, flushSync }) {
		const before = document.head.querySelectorAll('style').length;
		const a = document.createElement('ce-t-css-shadow');
		const b = document.createElement('ce-t-css-shadow');
		document.body.append(a, b);
		await Promise.resolve();
		flushSync();
		for (const el of [a, b]) {
			const styles = el.shadowRoot.querySelectorAll('style');
			assert.equal(styles.length, 1);
			assert.equal(getComputedStyle(el.shadowRoot.querySelector('p')).color, 'rgb(255, 0, 0)');
		}
		assert.equal(document.head.querySelectorAll('style').length, before);
		a.remove();
		b.remove();
	}
});
