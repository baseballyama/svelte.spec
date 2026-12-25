import { defineTest } from '#harness';

export default defineTest({
	spec: ['ssr.render.ondestroy-throw-failed'],
	description: 'When a component with a bind: directive on a child component throws during server rendering, the onDestroy callbacks of the child still run',
	kind: 'runtime',
	modes: ['server'],
	testServer({ module, assert, logs }) {
		assert.equal(module.run(), 'failed');
		assert.deepEqual(logs, ['destroy child', 'destroy parent']);
	}
});
