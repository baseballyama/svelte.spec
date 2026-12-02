import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.self-invalidation"],
	description: "A write performed inside untrack to a value that the effect read outside untrack still invalidates the effect, which re-runs until the value settles (ported from runtime-runes/effect-loop-2)",
	kind: "runtime",
	html: "<p>Over 10</p><button>increment</button><button>reset</button>",
	ssrHtml: "<p>0</p><button>increment</button><button>reset</button>",
	test({ assert, target, flushSync }) {
		const [inc, reset] = target.querySelectorAll('button');
		inc.click();
		reset.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>Over 10</p><button>increment</button><button>reset</button>');
	}
});
