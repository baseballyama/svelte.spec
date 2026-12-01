import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.class.shadow-default', 'ce.lifecycle.target'],
	description: 'Without a shadow option, and with shadow: "open", the constructor attaches an open shadow root before the element is connected, and the instance renders into it (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		for (const [tag, text] of [
			['ce-t-shadow-default', 'default'],
			['ce-t-shadow-open', 'open']
		]) {
			const el = document.createElement(tag);
			assert.ok(el.shadowRoot instanceof ShadowRoot);
			assert.equal(el.shadowRoot.mode, 'open');
			assert.equal(el.shadowRoot.innerHTML, '');
			el.textContent = 'light';
			document.body.append(el);
			await Promise.resolve();
			assert.htmlEqual(el.shadowRoot.innerHTML, `<p>${text}</p>`);
			assert.equal(el.innerHTML, 'light');
			el.remove();
		}
	}
});
