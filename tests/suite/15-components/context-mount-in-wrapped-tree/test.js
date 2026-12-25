import { defineTest } from '#harness';

export default defineTest({
	spec: ['context.mount-isolation', 'component.mount.context-parent'],
	description: 'The context of a wrapper function is also visible to a tree that a component of the wrapped tree mounts without a context option, not to one mounted with it or to another tree (client only: an event handler mounts the trees)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, logs, flushSync }) {
		target.querySelector('button')?.click();
		flushSync();
		assert.deepEqual(logs, ['inherits set', 'option undefined', 'other undefined']);
	}
});
