import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.placement.valid', 'derived.class-field'],
	description: 'A constructor assignment to this[0] with a numeric literal key declares a reactive derived field. Client only: on the server, constructor assignments with a literal key are a reference defect tested by derived-field-literal-key-server',
	kind: 'runtime',
	modes: ['client'],
	test({ assert, module, logs }) {
		module.run();
		assert.deepEqual(logs, [2, 4]);
	}
});
