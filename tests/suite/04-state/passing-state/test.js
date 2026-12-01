import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.passing.value", "state.passing.proxy", "state.passing.accessor"],
	description: "A primitive passed to a function is a snapshot of the value; a proxy and a getter stay live",
	kind: 'runtime',
	html: '<button>1 1 1 10</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1 2 2 20</button>');
	}
});
