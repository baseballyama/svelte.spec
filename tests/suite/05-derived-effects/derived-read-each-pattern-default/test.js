import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.server'],
	description:
		'A derived in a default value of the context pattern of an each block gives its value (expected failure of the server: the reference passes the internal function)',
	kind: 'runtime',
	html: '<p>2</p><p>5</p><button>+</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>4</p><p>5</p><button>+</button>');
	}
});
