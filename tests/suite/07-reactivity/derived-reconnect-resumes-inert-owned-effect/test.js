import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.paused-not-run', 'reactivity.inv.inert-resume', 'reactivity.derived.disconnect-owned-effects'],
	description: 'An effect owned by a derived of a paused component is suspended when the derived disconnects, and runs again when the derived is connected again, although it is inert',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const [hide, read] = target.querySelectorAll('button');
		assert.htmlEqual(target.querySelector('output').innerHTML, '1');
		assert.deepEqual(logs.splice(0), ['run']);

		hide.click();
		flushSync();
		assert.ok(target.querySelector('p') !== null);
		assert.deepEqual(logs, []);

		read.click();
		flushSync();
		assert.deepEqual(logs.splice(0), ['teardown']);

		read.click();
		flushSync();
		assert.htmlEqual(target.querySelector('output').innerHTML, '1');
		assert.deepEqual(logs, ['run']);
	}
});
