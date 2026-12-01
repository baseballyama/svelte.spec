import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.break'],
	description: 'break $ ends the current run of a reactive statement',
	kind: 'runtime',
	html: '<button>end</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>start</button>');
	}
});
