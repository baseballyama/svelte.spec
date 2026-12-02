import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.bind'],
	description: 'An assignment to a bound prop in the child updates the parent binding and the parent reactive statements that depend on it',
	kind: 'runtime',
	html: '<button>0</button><p>0</p>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><p>2</p>');
	}
});
