import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.state", "decl.derived"],
	description: "State and derived declarations in declaration tags are reactive, and each each-item has its own state",
	kind: "runtime",
	html: "<button>a0 0</button><button>b0 0</button>",

	test({ target, assert, flushSync }) {
		const [a] = target.querySelectorAll('button');
		a.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>a1 1</button><button>b0 0</button>');
	}
});
