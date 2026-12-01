import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.owned-derived"],
	description: "An effect created while evaluating a derived that was created inside an effect is allowed; it is destroyed when the derived is re-evaluated",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, '1');
		assert.deepEqual(logs, ['effect 0', 'teardown 0', 'effect 1']);
	}
});
