import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.not-callable'],
	description: 'A $effect call whose argument is not callable succeeds; running the effect throws a TypeError',
	kind: 'runtime',
	modes: ['client'],
	test({ assert, module, logs, flushSync }) {
		module.run(flushSync);
		assert.deepEqual(logs, ['after $effect(5)', true]);
	}
});
