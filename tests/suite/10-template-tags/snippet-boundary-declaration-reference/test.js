import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.props.boundary-const-reference'],
	description:
		'A failed snippet can read declaration tags of the boundary content whose values are not known at compile time',
	kind: 'runtime',
	html: '<button>fail</button><p>ok</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>fail</button><b>2 3</b>');
	}
});
