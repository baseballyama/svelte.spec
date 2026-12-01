import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.read.reactive', 'props.rest.reactive'],
	description: 'Props passed with a spread attribute are read reactively, including properties added later',
	kind: 'runtime',
	html: '<button>change</button><p>1 </p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>change</button><p>2 b</p>');
	}
});
