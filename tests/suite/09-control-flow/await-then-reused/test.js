import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.then-update'],
	description: 'When the then branch is selected again, its content is kept and the then value is updated',
	kind: 'runtime',
	html: '<button>inc</button><output><b>1</b></output>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const b = output.querySelector('b');
		button.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<b>2</b>');
		assert.equal(output.querySelector('b'), b);
	}
});
