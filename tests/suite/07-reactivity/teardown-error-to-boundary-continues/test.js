import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.error.teardown'],
	description: 'When an error boundary handles the exception of a teardown, the destruction continues: the teardowns of the other effects destroyed with it still run (client and hydrate: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	async test({ target, assert, flushSync, logs, tick }) {
		target.querySelector('button').click();
		flushSync();
		await tick();
		assert.ok(logs.includes('td1'), 'the throwing teardown ran');
		assert.ok(logs.includes('td2'), 'the other teardown ran');
		assert.ok(logs.includes('onerror teardown failed'), 'the boundary handled the exception');
		assert.equal(logs.length, 3);
	}
});
