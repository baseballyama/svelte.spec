import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.inv.derived-value', 'derived.read.current'],
	description: 'A connected derived whose function caught the exception that the check of a dependency threw keeps the value that it computed from it until a source that it depends on is written, although the dependency has another value now (client only: effect roots do not run on the server)',
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	test({ module, assert, flushSync }) {
		assert.deepEqual(module.run(flushSync), [0, 'thrown boom', 'caught boom', 'thrown boom', 0]);
	}
});
