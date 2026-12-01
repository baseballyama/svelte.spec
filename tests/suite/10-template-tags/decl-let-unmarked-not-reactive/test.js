import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.let-plain"],
	description: "In an unmarked legacy component, a let declaration tag is not reactive",
	kind: "runtime",
	html: "<button>b</button><p>0</p>",

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>b</button><p>0</p>');
	}
});
