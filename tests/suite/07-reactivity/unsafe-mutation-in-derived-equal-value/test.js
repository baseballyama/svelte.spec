import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.set.unsafe-mutation.derived'],
	description: 'Inside a derived, a write of a source it did not create is refused whether or not the value would change (the check comes before the equality check), and a refused write leaves the source unchanged',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<p>refused refused refused refused</p><button>read</button>',
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['values 1 1']);
	}
});
