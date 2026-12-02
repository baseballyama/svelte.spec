import { defineTest } from '#harness';

export default defineTest({
	spec: ['if.update.switch', 'if.update.same-branch'],
	description: 'When the state read by a branch and its test change together so that the test becomes falsy, the branch is removed without evaluating its content with the new state (svelte test if-dependency-order)',
	kind: 'runtime',
	html: '<button>click</button><p>expires in 2</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>click</button><p>expires in 1</p>');
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '');
	}
});
