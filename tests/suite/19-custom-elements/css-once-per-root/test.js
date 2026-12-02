import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.css-injected'],
	description: 'The style sheet of a custom element component is added once per root node: once to each shadow root, and once to the head for any number of hosts without a shadow root (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const before = document.head.querySelectorAll('style').length;
		const s1 = document.createElement('ce-t-css-once-shadow');
		const s2 = document.createElement('ce-t-css-once-shadow');
		const l1 = document.createElement('ce-t-css-once-light');
		const l2 = document.createElement('ce-t-css-once-light');
		document.body.append(s1, s2, l1, l2);
		await Promise.resolve();
		flushSync();
		assert.equal(s1.shadowRoot.querySelectorAll('style').length, 1);
		assert.equal(s2.shadowRoot.querySelectorAll('style').length, 1);
		assert.equal(getComputedStyle(s1.shadowRoot.querySelector('p')).color, 'rgb(0, 128, 0)');
		assert.equal(getComputedStyle(s2.shadowRoot.querySelector('p')).color, 'rgb(0, 128, 0)');
		assert.equal(document.head.querySelectorAll('style').length, before + 1);
		assert.equal(getComputedStyle(l1.querySelector('p')).color, 'rgb(0, 0, 255)');
		assert.equal(getComputedStyle(l2.querySelector('p')).color, 'rgb(0, 0, 255)');
		s1.remove();
		s2.remove();
		l1.remove();
		l2.remove();
	}
});
