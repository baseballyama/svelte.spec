import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.call', 'use.update', 'use.name.scope'],
	description: 'A parameter expression that reads the each context and index is evaluated per item; a change of the item calls update of that item only; a function parameter closes over its own item',
	kind: 'runtime',
	html: '<button>rename</button><p>x</p><p>y</p><output></output>',
	test({ target, assert, logs, flushSync }) {
		assert.deepEqual(logs, [['called', '0:x'], ['called', '1:y']]);
		const [, second] = target.querySelectorAll('p');
		second.click();
		flushSync();
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, 'y');
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['called', '0:x'], ['called', '1:y'], ['update', '1:z']]);
		second.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, 'z');
	}
});
