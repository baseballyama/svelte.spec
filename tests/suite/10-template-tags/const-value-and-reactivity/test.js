import { defineTest } from '#harness';

export default defineTest({
	spec: ["const.value", "const.reactive", "const.before-use"],
	description: "A const tag binds its pattern to the value of its initializer, updates when dependencies change, and is visible before the tag",
	kind: "runtime",
	html: "<button>grow</button><p>6 2x3</p>",

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>grow</button><p>9 3x3</p>');
	}
});
