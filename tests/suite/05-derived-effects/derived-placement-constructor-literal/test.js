import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.placement.valid', 'derived.class-field'],
	description: "A constructor assignment to this['x'] with a literal key declares a derived field (client; the server is tested by derived-field-literal-key-server)",
	kind: 'runtime',
	modes: ['client'],
	test({ assert, module, logs }) {
		module.run();
		assert.deepEqual(logs, [2, 4]);
	}
});
