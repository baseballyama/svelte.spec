import { defineTest } from '#harness';

export default defineTest({
	spec: ['context.parent.render-tree', 'context.in-reaction', 'context.snippet-content'],
	description: 'getContext in the content of a component element, or in a snippet passed to it, reads the context of the component that renders the snippet, also when the expression runs again',
	kind: 'runtime',
	html: '<button>inc</button><span>main</span><b>0 foo</b><i>0 foo</i>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><span>main</span><b>1 foo</b><i>1 foo</i>');
	}
});
