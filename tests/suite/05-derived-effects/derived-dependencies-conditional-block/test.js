import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.deps.sync","derived.deps.dynamic"],
	description: "A derived read by an {#if} condition and inside the branch keeps working after the branch is removed and re-created (ported from runtime-runes/derived-dependencies-2)",
	kind: "runtime",
	html: "<button>toggle a</button><button>toggle b</button> true/true/true",
	test({ assert, target, flushSync }) {
		const [btn1, btn2] = target.querySelectorAll('button');
		btn1.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle a</button><button>toggle b</button> false/true/true');
		btn2.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle a</button><button>toggle b</button>');
		btn2.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle a</button><button>toggle b</button> false/true/true');
	}
});
