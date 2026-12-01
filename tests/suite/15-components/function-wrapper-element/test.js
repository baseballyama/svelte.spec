import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.function.wrapper'],
	description: 'A function that calls a component with the arguments it receives and returns the result can be used as a component; it runs in the context of the component instance being created',
	kind: 'runtime',
	html: '<button>change</button><p>hello world</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>change</button><p>hello you</p>');
	}
});
