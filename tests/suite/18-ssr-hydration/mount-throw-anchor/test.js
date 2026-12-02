import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.mount.throw'],
	description: 'When an expression of the template of a child throws during mount with an anchor, in development mode, mount throws that exception and the target keeps exactly its previous elements and text, before and after the anchor',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	test({ module, target, assert }) {
		const error = module.run(target);
		assert.ok(error instanceof Error);
		// in development mode the reference appends a component stack to the message (implementation-defined)
		assert.ok(error.message.startsWith('template boom'));
		assert.htmlEqual(target.innerHTML, '<b>first</b><i>last</i>');
		assert.deepEqual([...target.children].map((e) => e.tagName), ['B', 'I']);
		assert.equal(target.textContent, 'firstlast');
		target.innerHTML = '';
	}
});
