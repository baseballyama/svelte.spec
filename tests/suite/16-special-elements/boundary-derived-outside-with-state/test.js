import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.catch.update', 'svelte-boundary.catch.update-outside-derived', 'reactivity.error.effect-boundary'],
	description:
		'A template expression of a boundary reads changed state and then a derived declared outside the boundary that throws: the effect is already known to be dirty, so it runs, the derived throws inside it, and the boundary handles the exception (as sveltejs/svelte error-boundary-19 and error-boundary-30)',
	kind: 'runtime',
	html: '<button>change</button> 0 / 0',
	test({ target, flushSync, logs, assert }) {
		const button = target.querySelector('button');
		flushSync(() => button.click());
		assert.htmlEqual(target.innerHTML, '<button>change</button><p>failed</p>');
		assert.deepEqual(logs, ['onerror kaboom']);
	}
});
