import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.class.extend', 'ce.compile.define'],
	description:
		'An extend expression whose value is falsy counts as absent: the generated class is defined (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		for (const name of ['undefined', 'null', 'false']) {
			const el = document.createElement('ce-t-extend-falsy-' + name);
			document.body.append(el);
			await Promise.resolve();
			assert.htmlEqual(el.shadowRoot.innerHTML, `<p>${name}</p>`);
			el.remove();
		}
	}
});
