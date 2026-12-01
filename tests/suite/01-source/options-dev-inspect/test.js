import { defineTest } from '#harness';

export default defineTest({
spec: ['options.dev.diagnostics'],
	description: 'With dev: true, development-only behavior such as $inspect logging happens (client only: $inspect does not log on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },

	test({ target, assert, flushSync, logs }) {
		const initial = logs.length;
		assert.ok(initial > 0, '$inspect logs on creation');
		target.querySelector('button').click();
		flushSync();
		assert.ok(logs.length > initial, '$inspect logs on update');
	}
});
