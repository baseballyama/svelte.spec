import { defineTest } from '#harness';

export default defineTest({
	spec: ['render.renders', 'render.callee-change'],
	description: 'The callee of a render tag can be a store subscription; when the store changes to another snippet the content is replaced (ported from runtime-runes/snippet-store)',
	kind: 'runtime',
	html: '<button>change</button><p>hello world</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>change</button><p>bye</p>');
	}
});
