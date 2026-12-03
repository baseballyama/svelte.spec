import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.catch.update-outside-derived', 'reactivity.derived.evaluated-by-dependents', 'sec-handleerror'],
	description:
		'A derived declared in the script (outside the boundary) throws while the runtime checks whether a template effect of the boundary, which reads only that derived, must re-run: the exception goes to the derived owner, which has no boundary, so it propagates out of flushSync and the boundary does not handle it (as sveltejs/svelte error-boundary-12)',
	kind: 'runtime',
	html: '<button>change</button> 0',
	async test({ target, flushSync, logs, assert }) {
		const button = target.querySelector('button');
		assert.throws(() => flushSync(() => button.click()), /kaboom/);
		await Promise.resolve();
		await Promise.resolve();
		assert.deepEqual(logs, []);
		assert.equal(target.querySelector('p'), null);
	}
});
