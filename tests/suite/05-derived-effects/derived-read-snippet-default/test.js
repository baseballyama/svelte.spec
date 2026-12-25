import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.server', 'snippet.params.defaults', 'snippet.params.defaults-reactive'],
	description:
		'A derived in the default value of a snippet parameter gives its value (expected failure of the server: the reference passes the internal function)',
	kind: 'runtime',
	html: '<p>2</p><button>+</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>4</p><button>+</button>');
	}
});
