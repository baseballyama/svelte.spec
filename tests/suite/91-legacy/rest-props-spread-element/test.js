import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.rest-props'],
	description: 'Spreading $$restProps onto an element sets the attributes for the undeclared props only, and updates them',
	kind: 'runtime',
	html: '<label>L<input placeholder="a" id="i"></label><button>x</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<label>L<input placeholder="b" id="i"></label><button>x</button>');
	}
});
