import { defineTest } from '#harness';

export default defineTest({
	spec: ["render.callee-change"],
	description: "A child re-renders when the parent passes a different snippet prop",
	kind: "runtime",
	html: "<button>b</button><div><i>a</i></div>",

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>b</button><div><b>b</b></div>');
	}
});
