import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.catch.update-outside-derived', 'reactivity.derived.evaluated-by-dependents', 'sec-handleerror'],
	description:
		'A derived declared in the script of a component (outside the inner boundary of that component, inside an outer boundary) throws while the runtime checks whether a template effect of the inner boundary must re-run: the exception goes to the nearest boundary among the ancestors of the derived owner (the outer one), not to the inner boundary, and does not propagate out of flushSync',
	kind: 'runtime',
	html: '<button>change</button><span>0</span>',
	test({ target, flushSync, logs, assert }) {
		const button = target.querySelector('button');
		flushSync(() => button.click());
		assert.deepEqual(logs, ['outer onerror kaboom']);
		assert.htmlEqual(target.innerHTML, '<button>change</button><p>outer failed</p>');
	}
});
