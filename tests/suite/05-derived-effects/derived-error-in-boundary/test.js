import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.error', 'derived.error.boundary'],
	description: 'An exception thrown by a derived whose owner has run inside an error boundary goes to the boundary; the read does not throw and returns undefined',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		const [read, inc] = target.querySelectorAll('button');
		read.click();
		inc.click();
		read.click();
		flushSync();
		assert.deepEqual(logs, [['value', 0], ['value', undefined]]);
		assert.htmlEqual(target.innerHTML, '<p>failed boom</p>');
	}
});
