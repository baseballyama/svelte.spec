import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.lazy.recompute","derived.memo"],
	description: "A derived whose only reader is removed (by an {#if} block) and that is read again after its dependency changed returns the up-to-date value (ported from runtime-runes/derived-disconnect)",
	kind: "runtime",
	html: "<p>a</p><button>switch</button><button>toggle</button>",
	test({ assert, target, flushSync }) {
		const [sw, toggle] = target.querySelectorAll('button');
		sw.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>b</p><button>switch</button><button>toggle</button>');
		toggle.click();
		flushSync();
		sw.click();
		flushSync();
		toggle.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>a</p><button>switch</button><button>toggle</button>');
		sw.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>b</p><button>switch</button><button>toggle</button>');
	}
});
