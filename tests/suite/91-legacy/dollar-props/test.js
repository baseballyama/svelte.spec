import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.dollar-props'],
	description: '$$props contains every prop passed to the component, including declared ones, and is reactive',
	kind: 'runtime',
	html: '<p>{"a":1,"b":2,"c":"3"} 1</p><button>x</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>{"a":1,"b":3,"c":"3"} 1</p><button>x</button>');
	}
});
