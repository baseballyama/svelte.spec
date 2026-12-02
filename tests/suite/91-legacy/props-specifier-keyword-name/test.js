import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.specifier', 'legacy.props.update'],
	description: 'An export specifier can give a prop a name that is a reserved word, such as class',
	kind: 'runtime',
	html: '<p>big</p><p>none</p><button>x</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>small</p><p>none</p><button>x</button>');
	}
});
