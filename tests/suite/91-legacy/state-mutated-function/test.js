import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.mutation'],
	description: 'A function declaration that is mutated and referenced in the template is legacy state: the component renders it and a mutation updates the template (expected failure on the client: the reference reads the function as a source that is never created and throws)',
	kind: 'runtime',
	html: '<button>1</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>2</button>');
	}
});
