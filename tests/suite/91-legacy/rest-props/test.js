import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.rest-props'],
	description: '$$restProps contains the props that are not declared with export (by declaration or specifier) and are not exports, and is reactive',
	kind: 'runtime',
	html: '<input placeholder="x" id="i"><p>1 2 placeholder,id</p><button>x</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.equal(target.querySelector('input').placeholder, 'y');
	}
});
