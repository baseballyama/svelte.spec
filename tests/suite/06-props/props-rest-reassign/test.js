import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.rest.reassign'],
	description: 'Reassigning the rest binding is not reactive: the template is not updated',
	kind: 'runtime',
	html: '<button>p</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>p</button>');
	}
});
