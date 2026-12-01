import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.lifecycle.unknown-attributes', 'ce.attr.unobserved'],
	description: 'Attributes outside the props definition are passed as props under their own names at creation; later changes to them are ignored (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-unknown-attributes name="n" id="i" data-x="d"></ce-t-unknown-attributes>';
		const el = host.firstChild;
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>n {"id":"i","data-x":"d"}</p>');
		el.setAttribute('data-x', 'changed');
		el.setAttribute('data-y', 'new');
		flushSync();
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>n {"id":"i","data-x":"d"}</p>');
		host.remove();
	}
});
