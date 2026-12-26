import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.dollar-props-write'],
	description: 'Assigning the name of a declared prop to $$restProps has no effect: the key still reads as undefined; no assignment to $$restProps changes the prop or $$props',
	kind: 'runtime',
	html: '<p>1 1 2 {"b":2} undefined</p><button>write</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>1 1 2 {"b":"B"} undefined</p><button>write</button>');
	}
});
