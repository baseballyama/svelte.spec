import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.mutation'],
	description: 'Mutating a bound prop object in the child invalidates the prop and the bound variable of the parent',
	kind: 'runtime',
	html: '<button>0</button><p>0</p>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><p>1</p>');
	}
});
