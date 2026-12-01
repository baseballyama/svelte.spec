import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.decl.const"],
	description: "A const state variable holding a proxy can be mutated reactively",
	kind: 'runtime',
	html: '<button>0</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button>');
	}
});
