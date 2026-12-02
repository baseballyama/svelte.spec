import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.owned-derived"],
	description: "An effect created by a derived function runs after the flush and may write state created by the same evaluation (ported from runtime-runes/effect-inside-derived)",
	kind: "runtime",
	modes: ["client","hydrate"],
	html: "<button>clicks: 0</button>",
	test({ assert, target, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>clicks: 1</button>');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>clicks: 2</button>');
	}
});
