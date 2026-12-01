import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.group.each'],
	description: 'An outer each block contributes to the binding groups through the collection of an inner each block: members of different outer items are in different binding groups even at the same inner index',
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const [output] = target.querySelectorAll('output');
		const click = (value) => {
			target.querySelector(`input[value=${value}]`).click();
			flushSync();
		};
		click('x1');
		click('y2');
		assert.equal(output.textContent, '[[["x1"]],[["y2"]]]');
		click('x2');
		assert.equal(output.textContent, '[[["x1","x2"]],[["y2"]]]');
	}
});
