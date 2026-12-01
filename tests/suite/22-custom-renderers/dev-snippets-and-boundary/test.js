import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.snippet.owner","renderer.snippet.cross","renderer.construct.svelte-element","renderer.construct.boundary"],
	description: "In development mode, snippets with arguments (rendered in place and across crossings), children, svelte:element and svelte:boundary render through the renderer, no runtime warning is emitted (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true, experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs, warnings }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
		const instance = svelte.mount(module.Scene, { target: root, renderer: r });
		flushSync();
		assert.equal(
			R.serialize(root).replace(/>\s+</g, '><'),
			'<box><own>b 2</own></box><dom-host><p><custom-root><item>a 1</item></custom-root><custom-root><kid>child</kid></custom-root></p></dom-host><x-el>el</x-el><content>fine</content>'
		);
		instance.boom();
		flushSync();
		assert.equal(R.serialize(R.find(root, 'failed')), '<failed>oops</failed>');
		assert.equal(R.find(root, 'content'), undefined);
		assert.deepEqual(warnings, []);
	}
});
