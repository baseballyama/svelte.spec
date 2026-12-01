import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.lazy.recompute"],
	description: "Writing a dependency of a derived read by the template does not evaluate the derived synchronously; it is evaluated when the template update runs",
	kind: 'runtime',
	test({ assert, target, logs, flushSync }) {
		logs.length = 0;
		target.querySelector('button').click();
		assert.deepEqual(logs, ['set']);
		flushSync();
		assert.deepEqual(logs, ['set', 'compute']);
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, '10');
	}
});
