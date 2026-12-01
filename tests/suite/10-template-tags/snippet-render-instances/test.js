import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.render.body", "snippet.render.instances"],
	description: "Each render of a snippet creates an independent instance of its body, with its own state",
	kind: "runtime",
	html: "<button>a0</button><button>b0</button>",

	test({ target, assert, flushSync }) {
		const [a, b] = target.querySelectorAll('button');
		a.click();
		a.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>a2</button><button>b0</button>');
		assert.notEqual(a, b);
	}
});
