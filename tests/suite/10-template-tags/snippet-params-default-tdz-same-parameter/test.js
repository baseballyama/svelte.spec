import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.params.defaults-tdz.lazy'],
	description: 'On the client outside development mode, a default value that reads its own parameter, or a name of its own pattern that is not initialized yet, does not make rendering throw (the value that it reads is unspecified)',
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert }) {
		assert.deepEqual([...target.querySelectorAll('i')].map((i) => i.textContent), ['1', '2', 'self']);
	}
});
