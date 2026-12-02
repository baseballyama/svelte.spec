import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.passing.accessor", "state.placement.valid"],
	description: "State declared in a function and exposed through a getter stays reactive for its readers (port of runtime-runes/wrapped-$state)",
	kind: 'runtime',
	html: '<button>Add entry</button><p>x</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>Add entry</button><p>x</p><p>y</p><button>Remove entry</button>');
		target.querySelectorAll('button')[1].click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>Add entry</button><p>x</p>');
	}
});
