import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.error.effect-boundary', 'reactivity.error.creation'],
	description: 'An exception of the first run of a pre effect is thrown to the code that created the effect, which can catch it; the enclosing boundary then does not receive it (client only: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<p>content</p>',

	test({ assert, logs }) {
		assert.deepEqual(logs, ['caught first run']);
	}
});
