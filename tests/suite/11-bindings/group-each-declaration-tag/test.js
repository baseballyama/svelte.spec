import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.group.each'],
	description: 'A binding expression that references a declaration tag directly in the body of an each block forms a separate binding group for each item',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync }) {
		const inputs = target.querySelectorAll('input');
		inputs[0].click();
		flushSync();
		inputs[3].click();
		flushSync();
		assert.equal(target.querySelector('p').textContent, '[["a"],["b"]]');
	}
});
