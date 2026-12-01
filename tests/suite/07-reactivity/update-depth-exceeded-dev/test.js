import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.depth-exceeded'],
	description: 'Two effects that invalidate each other forever make flushSync() throw effect_update_depth_exceeded, in development mode too',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	runtimeError: 'effect_update_depth_exceeded',
	test({ target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
	}
});
