import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.reactive"],
	description: "An effect created in the constructor that writes a private state field updates the template; on the server effects do not run (port of runtime-runes/class-state-constructor-closure)",
	kind: 'runtime',
	html: '<button>10</button>',
	ssrHtml: '<button>0</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>11</button>');
	}
});
