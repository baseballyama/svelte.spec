import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.runtime.spread'],
	description: 'On the client, the bound value wins over a property of the same name of a spread attribute at setup, whatever the order; a later change of the spread object sets the element property without assigning the bound value (client only: the server and hydrate parts are tested by input-spread-precedence-server)',
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync }) {
		const [a, b, box] = target.querySelectorAll('input');
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(a.value, 'bound');
		assert.equal(b.value, 'bound');
		assert.equal(box.checked, true);
		assert.equal(output.textContent, 'bound bound true');
		button.click();
		flushSync();
		assert.equal(a.value, 'spread2');
		assert.equal(b.value, 'spread2');
		assert.equal(output.textContent, 'bound bound true');
	}
});
