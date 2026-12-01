import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.nullish"],
	description: "A store subscription to undefined or null evaluates to undefined",
	kind: 'runtime',
	compileOptions: {dev: true},
	html: "<button>set</button><p>undefined undefined</p>",

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>set</button><p>5 undefined</p>');
	}
});
