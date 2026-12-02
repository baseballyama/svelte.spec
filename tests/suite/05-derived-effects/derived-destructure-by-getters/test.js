import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.destructure"],
	description: "Destructuring a $derived.by whose function is a variable, and destructuring an object with getters: each variable reads its property through the getter, so state read by the getter is a dependency (ported from runtime-runes/destructure-derived-by and destructure-derived-object)",
	kind: "runtime",
	html: "<button>clicks: 0</button><button>0 0</button>",
	test({ assert, target, flushSync }) {
		const [b1, b2] = target.querySelectorAll('button');
		b1.click();
		flushSync();
		b2.click();
		flushSync();
		b2.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>clicks: 1</button><button>2 2</button>');
	}
});
