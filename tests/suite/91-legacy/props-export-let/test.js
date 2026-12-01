import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.declare', 'legacy.props.update', 'legacy.props.default'],
	description: 'Each exported let declaration is a prop; the initializer is the default value; the prop follows the value passed by the parent',
	kind: 'runtime',
	html: '<p>Hello a</p><p>Hi b</p><button>x</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>Hello c</p><p>Hi b</p><button>x</button>');
	}
});
