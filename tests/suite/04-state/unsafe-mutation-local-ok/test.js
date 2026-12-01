import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.unsafe-mutation.local"],
	description: "State and proxies created inside a derived can be written during its evaluation",
	kind: 'runtime',
	html: '<button>10 1 items</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>20 1 items</button>');
	}
});
