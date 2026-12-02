import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.proxy", "state.field.logical-assignment"],
	description: "Objects stored in private $state fields by ||=, &&= and ??= are state proxies (port of runtime-runes/class-private-fields-assignment-shorthand)",
	kind: 'runtime',
	html: '<button>inc</button><p>a:0</p><p>b:0</p><p>c:0</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p>a:1</p><p>b:2</p><p>c:3</p>');
	}
});
