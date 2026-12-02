import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.passing.accessor"],
	description: "State declared in a loop body and exposed through defineProperty accessors is reactive (port of runtime-runes/wrapped-$state-2)",
	kind: 'runtime',
	html: '<button>foo</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>bar</button>');
	}
});
