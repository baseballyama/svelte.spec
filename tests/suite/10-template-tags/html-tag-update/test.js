import { defineTest } from '#harness';

export default defineTest({
	spec: ["html-tag.update", "html-tag.nullish"],
	description: "When the value changes, the previously inserted nodes are replaced; an equal value leaves the DOM unchanged",
	kind: "runtime",
	html: "<button>change</button><button>clear</button><button>same</button><p>x<b>a</b><i>b</i>y</p>",

	test({ target, assert, flushSync }) {
		const [change, clear, same] = target.querySelectorAll('button');
		const b = target.querySelector('b');
		same.click();
		flushSync();
		assert.equal(target.querySelector('b'), b);
		change.click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, 'x<u>c</u>y');
		clear.click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, 'xy');
	}
});
