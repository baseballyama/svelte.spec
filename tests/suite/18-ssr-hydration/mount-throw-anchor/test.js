import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.mount.throw'],
	description: 'When an expression of the template of a child throws during mount with an anchor, in development mode, mount throws that exception and the target keeps exactly its previous elements and text, before and after the anchor',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	test({ module, target, assert }) {
		const anchor = module.prepare(target);
		const error = module.run(target, anchor);
		// the same exception object; its message and stack are not compared (development mode may change them, Annex E)
		assert.ok(error !== null && error === globalThis.__ssr18_boom);
		delete globalThis.__ssr18_boom;
		assert.htmlEqual(target.innerHTML, '<b>first</b><i>last</i>');
		assert.deepEqual([...target.children].map((e) => e.tagName), ['B', 'I']);
		assert.ok(target.children[1] === anchor, 'the anchor element is kept');
		assert.equal(target.textContent, 'firstlast');
		target.innerHTML = '';
	}
});
