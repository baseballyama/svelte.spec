import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.dynamic.reactive'],
	description: 'Component names bound by a {@const} tag or a snippet parameter are dynamic',
	kind: 'runtime',
	html: '<button>swap</button><p>A</p><p>A</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>swap</button><p>B</p><p>B</p>');
	}
});
