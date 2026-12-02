import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.forms", "state.field.reactive"],
	description: "A state field named by a string literal is reactive in the template and in attributes (port of runtime-runes/class-state-with-literal)",
	kind: 'runtime',
	html: '<button aria-pressed="false">false</button>',

	test({ target, assert, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button aria-pressed="true">true</button>');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button aria-pressed="false">false</button>');
	}
});
