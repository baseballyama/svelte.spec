import { defineTest } from '#harness';

export default defineTest({
	spec: ["render.optional"],
	description: "An optional render tag renders nothing while its callee is nullish and renders the snippet once it is set",
	kind: "runtime",
	html: "<button>toggle</button><div></div><p></p>",

	test({ target, assert, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><div><b>x</b></div><p><b>x</b></p>');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><div></div><p></p>');
	}
});
