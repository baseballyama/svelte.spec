import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.private-receiver"],
	description: "A private state field accessed through a local variable that holds this reads and writes the same source (adapted from runtime-runes/class-private-fields-reassigned-this)",
	kind: 'runtime',
	html: '<button>1 1</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>2 2</button>');
	}
});
