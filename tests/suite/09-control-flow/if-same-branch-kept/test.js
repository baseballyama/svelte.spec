import { defineTest } from '#harness';

export default defineTest({
	spec: ['if.update.same-branch'],
	description: 'When re-evaluation selects the branch that is already rendered, its content is kept and updated in place',
	kind: 'runtime',
	html: '<button>inc</button><output><span>1</span></output>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const span = output.querySelector('span');
		button.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<span>2</span>');
		assert.equal(output.querySelector('span'), span);
	}
});
