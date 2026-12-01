import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.class.shadow-none', 'ce.lifecycle.target'],
	description: 'With shadow: "none" no shadow root is attached; the instance renders into the element after its existing children and its styles go to the document (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-shadow-none name="you"><span>light</span></ce-t-shadow-none>';
		const el = host.firstChild;
		assert.equal(el.shadowRoot, null);
		await Promise.resolve();
		flushSync();
		assert.equal(el.shadowRoot, null);
		assert.htmlEqual(el.innerHTML, '<span>light</span><p class="red">hello you</p>');
		assert.equal(getComputedStyle(el.querySelector('p')).color, 'rgb(255, 0, 0)');
		host.remove();
	}
});
