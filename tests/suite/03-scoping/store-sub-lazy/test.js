import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.lazy"],
	description: "A store subscription that is not evaluated does not subscribe",
	kind: 'runtime',
	html: "<button>show</button>",

	test({ target, assert, logs, flushSync }) {
		assert.deepEqual(logs, []);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['s: subscribe']);
		assert.htmlEqual(target.innerHTML, '<button>show</button><p>v</p>');
	},

	testServer({ logs, assert }) {
		assert.deepEqual(logs, []);
	}
});
