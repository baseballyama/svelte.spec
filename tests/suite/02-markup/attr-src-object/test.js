import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.property', 'attr.runtime.alias-case', 'attr.server.serialize'],
	description: 'srcObject (any case) is applied on the client through the srcObject property of the element (alias table), not as an attribute; server rendering serializes it as an attribute with SerializeAttribute (no hydrate mode: the server-rendered attribute is left in place)',
	modes: ['client', 'server'],
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<video></video><video></video>',
	ssrHtml: '<video srcobject="[object Object]"></video><video srcobject="[object Object]"></video>',
	test: ({ target, assert }) => {
		const [a, b] = target.querySelectorAll('video');
		assert.equal(/** @type {any} */ (a).srcObject.id, 1);
		assert.equal(typeof (/** @type {any} */ (a).srcObject), 'object');
		assert.equal(typeof (/** @type {any} */ (b).srcObject), 'object');
		assert.equal(a.hasAttribute('srcobject'), false);
		assert.equal(b.hasAttribute('srcobject'), false);
	}
});
