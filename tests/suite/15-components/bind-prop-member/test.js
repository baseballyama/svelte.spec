import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.component.set'],
	description: 'The expression of a component binding may be a member expression; the child assignment assigns that member',
	kind: 'runtime',
	html: '<button>child 1</button><p>1</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>child 2</button><p>2</p>');
	}
});
