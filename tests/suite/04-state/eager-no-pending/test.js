import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.eager.no-pending"],
	description: "Without pending batches, $state.eager(e) in the template follows e",
	kind: 'runtime',
	html: '<button>0 0</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1 1</button>');
	}
});
