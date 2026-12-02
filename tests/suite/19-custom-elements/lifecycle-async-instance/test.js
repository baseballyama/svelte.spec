import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.lifecycle.deferred', 'ce.lifecycle.attributes', 'ce.attr.change'],
	description: 'With experimental.async, a hosted instance whose script awaits renders once the await settles, with the attribute values as props, and later attribute changes update it (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true, experimental: { async: true } },

	async test({ assert, tick, flushSync }) {
		const el = document.createElement('ce-t-async-instance');
		el.setAttribute('name', 'a');
		document.body.append(el);
		for (let i = 0; i < 5; i++) await tick();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>hello a</p>');
		el.setAttribute('name', 'b');
		await tick();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>hello b</p>');
		el.remove();
		await tick();
		assert.equal(el.shadowRoot.innerHTML, '');
	}
});
