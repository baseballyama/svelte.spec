import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.runtime.boolean","attr.runtime.update"],
	description: "A boolean attribute toggles with its value",
	kind: "runtime",
	compileOptions: {"runes":true},
	html: "<button>go</button> <input disabled=\"\">",
	test: ({ target, assert, flushSync }) => {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>go</button> <input>');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>go</button> <input disabled="">');
	}
});
