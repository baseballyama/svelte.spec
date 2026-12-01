import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.let-plain"],
	description: "Reassigning a plain let declaration changes the variable but does not update the template",
	kind: "runtime",
	html: "<button>0</button>",

	test({ target, assert, flushSync, logs }) {
		const button = target.querySelector('button');
		button.click();
		button.click();
		flushSync();
		assert.deepEqual(logs, [1, 2]);
		assert.htmlEqual(target.innerHTML, '<button>0</button>');
	}
});
