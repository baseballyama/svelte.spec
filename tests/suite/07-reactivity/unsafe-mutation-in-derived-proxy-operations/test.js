import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.set.unsafe-mutation.derived'],
	description: 'Inside a derived, every write to a state proxy it did not create is refused, whether or not it would change anything (assignment, new property, delete, defineProperty, array length, push, index beyond the end), and the refused writes leave the proxy untouched (ported from the svelte sample reactivity-refused-write, proxy writes)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync }) {
		const [allowed, snapshot] = target.querySelectorAll('output');
		assert.htmlEqual(allowed.innerHTML, '');
		flushSync(() => target.querySelector('button').click());
		assert.htmlEqual(snapshot.innerHTML, 'unchanged');
	}
});
