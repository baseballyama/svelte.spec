import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.key.volatile'],
	description: 'In development mode, a key expression that becomes volatile on an update throws each_key_volatile (client only: the error occurs after an update)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	runtimeError: 'each_key_volatile',

	test({ target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
	}
});
