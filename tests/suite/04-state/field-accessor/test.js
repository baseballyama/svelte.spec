import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.accessor"],
	description: "A public state field is a non-enumerable accessor of the prototype, not an own property (client only: the property shape on the server is implementation-defined)",
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert }) {
		assert.deepEqual(module.run(), [['id'], '{"id":1}', false, true, 'function', 'function', false, 'write']);
	}
});
