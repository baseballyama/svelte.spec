import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.derived.inert'],
	description: 'Reading a derived whose owner effect is inert (its branch is playing an outro), after its dependencies changed, returns its last value and (in development mode) warns derived_inert (client and hydrate: the server runs no transitions or handlers)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	runtimeWarnings: ['derived_inert'],
	test({ target, assert, flushSync, logs, raf }) {
		const [hide, inc, read] = target.querySelectorAll('button');
		hide.click();
		flushSync();
		raf.tick(10);
		inc.click();
		flushSync();
		read.click();
		assert.ok(target.querySelector('div'), 'the branch is still in the DOM');
		assert.htmlEqual(target.querySelector('p').innerHTML, '2');
		assert.deepEqual(logs, ['read 2']);
		raf.tick(2000);
	}
});
