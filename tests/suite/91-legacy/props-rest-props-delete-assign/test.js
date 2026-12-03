import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.rest-props-delete'],
	description: 'Assigning a key of $$restProps or $$props after deleting it does not restore it: it stays absent and reads as undefined',
	kind: 'runtime',
	html: '<p>{"k":1} 1 true</p><p>{"k":1} 1 true</p><button>f</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>{} false</p><p>{} false</p><button>f</button>');
	}
});
