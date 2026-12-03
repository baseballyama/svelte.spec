import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.inert.paused'],
	description: 'Reading, during an outro transition, a derived whose owner is paused by that outro and none of whose dependencies changed returns its memoized value without derived_inert. Transitions only run on the client',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, raf, flushSync }) {
		const [hide, read] = target.querySelectorAll('button');
		read.click();
		assert.deepEqual(logs, [2]);
		hide.click();
		flushSync();
		raf.tick(50);
		read.click();
		assert.deepEqual(logs, [2, 2]);
		raf.tick(200);
		assert.htmlEqual(target.innerHTML, '<button>hide</button>');
	}
});
