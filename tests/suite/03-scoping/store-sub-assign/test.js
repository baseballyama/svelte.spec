import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.assign"],
	description: "$store = v calls set(v) and evaluates to v",
	kind: 'runtime',
	html: "<button>set</button><p>1</p>",

	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['s: subscribe', 's: set 5', ['result', 5]]);
		assert.htmlEqual(target.innerHTML, '<button>set</button><p>5</p>');
	}
});
