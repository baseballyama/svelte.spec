import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.compound"],
	description: "Compound and logical assignments compute the new value from the current value and call set",
	kind: 'runtime',
	html: "<button>go</button><p>2 </p>",

	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['s: subscribe', 'n: subscribe', 's: set 5', 's: set 25', 'n: set "x"', [5, 25, 'x']]);
		assert.htmlEqual(target.innerHTML, '<button>go</button><p>25 x</p>');
	}
});
