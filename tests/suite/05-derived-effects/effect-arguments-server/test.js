import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.server', 'effect.server.arguments', 'effect.root.server'],
	description: 'The argument expressions of $effect, $effect.pre and $effect.root are evaluated on the client and never evaluated on the server, in statement and in expression position',
	kind: 'runtime',
	html: '<p>function </p>',
	test({ assert, logs, mode }) {
		if (mode === 'client') assert.deepEqual(logs, ['effect', 'pre', 'root-stmt', 'root-expr']);
	},
	testServer({ assert, logs }) {
		assert.deepEqual(logs, []);
	}
});
