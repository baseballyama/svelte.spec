import { defineTest } from '#harness';

export default defineTest({
	spec: ["attach.component.stable"],
	description: "Changing another prop of a component does not clean up or re-run an attachment passed to it through an attach tag",
	kind: 'runtime',
	html: '<button>count</button><p data-count="0"></p><p data-count="0"></p>',
	test({ target, assert, logs, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>count</button><p data-count="2"></p><p data-count="2"></p>');
		assert.deepEqual(logs, [['up', 'x'], 'inline up']);
	}
});
