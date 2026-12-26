import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.group.identity'],
	description: 'The key path of a binding expression does not contain its operators, so expressions that differ only in them are in one static group',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync }) {
		const inputs = target.querySelectorAll('input');
		inputs[0].click();
		flushSync();
		inputs[1].click();
		flushSync();
		assert.equal(target.querySelector('p').textContent, '[["a","b"],[],["a"]]');
	}
});
