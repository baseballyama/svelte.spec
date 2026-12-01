import { defineTest } from '#harness';

export default defineTest({
	spec: ["attach.tracking"],
	description: "State read synchronously by an attachment is tracked: a change cleans it up and calls it again; attach tags re-run independently",
	kind: 'runtime',
	html: '<button>color</button><div data-color="red"></div>',
	ssrHtml: '<button>color</button><div></div>',
	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.equal(target.querySelector('div').getAttribute('data-color'), 'blue');
		assert.deepEqual(logs, [['colorize', 'red'], ['resize', 1], ['uncolorize', 'red'], ['colorize', 'blue']]);
	}
});
