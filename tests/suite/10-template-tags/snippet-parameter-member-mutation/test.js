import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.parameter-assignment"],
	description: "Mutating a property of a parameter that is a state proxy updates the template",
	kind: "runtime",
	html: "<button>false</button>",

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>true</button>');
	}
});
