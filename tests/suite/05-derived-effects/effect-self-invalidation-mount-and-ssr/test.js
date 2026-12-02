import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.self-invalidation","effect.server"],
	description: "An effect that writes its own dependency settles within the flush of the mount and of every later change; on the server the effect does not run (ported from runtime-runes/effect-loop and effect-self-scheduling)",
	kind: "runtime",
	html: "<p>5</p><button>1</button><button>5</button><button>9</button>",
	ssrHtml: "<p>0</p><button>1</button><button>5</button><button>9</button>",
	test({ assert, target, flushSync }) {
		const [b1, b5] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		b1.click();
		flushSync();
		assert.htmlEqual(p.innerHTML, '5');
		b5.click();
		flushSync();
		assert.htmlEqual(p.innerHTML, '5');
	}
});
