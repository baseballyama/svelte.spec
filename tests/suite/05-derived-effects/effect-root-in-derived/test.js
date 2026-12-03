import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.root.in-derived'],
	description: 'An effect root created during the evaluation of a derived (here an unowned one) is allowed, is not owned by the derived, and survives its re-evaluation. Module test, client only: on the server the function of $effect.root is not called',
	kind: 'runtime',
	modes: ['client'],
	test({ assert, module, logs, flushSync }) {
		module.run(flushSync);
		assert.deepEqual(logs, ['read 0', 'root effect 0', 'read 1', 'root effect 1']);
	}
});
