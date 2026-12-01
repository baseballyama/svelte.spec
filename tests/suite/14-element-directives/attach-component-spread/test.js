import { defineTest } from '#harness';

export default defineTest({
	spec: ["attach.component.spread"],
	description: "Spreading the props (or rest props) of a component onto an element applies the attachments of its attach tags to that element",
	kind: 'runtime',
	html: '<button>hide</button><span class="inner">a</span><em>x</em>',
	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['attach', 'SPAN', 'inner'], ['attach', 'EM', ''], ['cleanup', 'SPAN'], ['cleanup', 'EM']]);
	}
});
