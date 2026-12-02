import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.shadowing', 'scope.fragment'],
	description: 'A declaration tag in a nested fragment shadows an instance binding of the same name; reassigning the instance binding does not change the inner one',
	kind: 'runtime',
	html: '<button>0</button><p>9</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><p>9</p>');
	}
});
