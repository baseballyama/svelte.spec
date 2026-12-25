import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.delegate.managed-boundary'],
	description: 'When an earlier listener of the same node has stopped propagation, only the first managed listener of the node runs a delegated handler, and only that of the innermost node, if it has one. Client modes only: events are not dispatched on the server',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],

	test({ target, assert, logs }) {
		const [x, y] = target.querySelectorAll('button');
		x.click();
		assert.deepEqual(logs, ['native section', 'button', 'first', 'second']);
		logs.length = 0;
		y.click();
		assert.deepEqual(logs, ['native section', 'first', 'second']);
	}
});
