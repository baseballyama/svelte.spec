import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.reassign.local'],
	description: 'A bindable prop that is not bound but comes from a spread of a state object: assigning it in the child changes the value the child reads, and not the state object of the parent',
	kind: 'runtime',
	html: '<button>p</button><p>p</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>local</button><p>p</p>');
	}
});
