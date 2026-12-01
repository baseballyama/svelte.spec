import { defineTest } from '#harness';

export default defineTest({
	spec: ["render.callee-change"],
	description: "When the callee evaluates to another snippet the content is replaced; the same snippet keeps its content",
	kind: "runtime",
	html: "<button>toggle</button><button>same</button><p>a</p>",

	test({ target, assert, flushSync }) {
		const [toggle, same] = target.querySelectorAll('button');
		const p = target.querySelector('p');
		same.click();
		flushSync();
		assert.equal(target.querySelector('p'), p);
		toggle.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><button>same</button><p>b</p>');
		toggle.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><button>same</button><p>a</p>');
		assert.notEqual(target.querySelector('p'), p);
	}
});
