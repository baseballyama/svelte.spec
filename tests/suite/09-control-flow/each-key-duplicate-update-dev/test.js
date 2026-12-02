import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.key.duplicate'],
	description: 'In development mode, an update that makes two keys equal throws each_key_duplicate (client only: the error occurs after an update)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	runtimeError: 'each_key_duplicate',

	test({ target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
	}
});
