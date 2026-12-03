import { defineTest } from '#harness';

export default defineTest({
	spec: ['attach.tracking', 'attach.legacy'],
	description: 'In legacy mode, a top-level variable read synchronously by an attachment is tracked: reassigning it cleans up the attachment and calls it again; the other attach tag is not re-run',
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
