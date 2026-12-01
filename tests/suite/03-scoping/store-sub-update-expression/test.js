import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.update-expression"],
	description: "Postfix updates evaluate to the old value, prefix updates to the new value; both call set",
	kind: 'runtime',
	html: "<button>go</button><p>1</p>",

	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['s: subscribe', 's: set 2', 's: set 3', 's: set 2', 's: set 1', [1, 3, 3, 1]]);
		assert.htmlEqual(target.innerHTML, '<button>go</button><p>1</p>');
	}
});
