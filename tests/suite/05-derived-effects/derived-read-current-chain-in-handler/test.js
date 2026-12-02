import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.read.current"],
	description: "Reading a derived of a derived after each write, before any flush, returns the value computed from the latest writes",
	kind: "runtime",
	html: "<button>go</button><p>3</p>",
	test({ assert, target, logs, flushSync }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, [3, 11, [12, 13]]);
		assert.htmlEqual(target.innerHTML, '<button>go</button><p>3</p>');
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>go</button><p>13</p>');
	}
});
