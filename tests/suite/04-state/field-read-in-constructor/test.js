import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.reactive"],
	description: "A class-field state field is initialized before the constructor body runs, which can read and then reassign it (port of runtime-runes/class-state-init-eager)",
	kind: 'runtime',
	html: '<button>0</button>',

	test({ target, assert, flushSync, logs }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button>');
		assert.deepEqual(logs, [100]);
	}
});
