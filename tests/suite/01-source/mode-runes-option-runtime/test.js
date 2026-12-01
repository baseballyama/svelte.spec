import { defineTest } from '#harness';

export default defineTest({
spec: ['options.runes', 'mode.option-true'],
	description: 'A component compiled with runes: true has runes semantics',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<button>0</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button>');
	}
});
