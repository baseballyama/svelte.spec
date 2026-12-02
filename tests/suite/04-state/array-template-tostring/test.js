import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.array.non-mutating"],
	description: "Rendering an array state proxy directly (its toString/join) depends on its elements and length (port of runtime-runes/array-to-string)",
	kind: 'runtime',
	html: '<button>add</button><span>1,2,3</span>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>add</button><span>1,2,3,4</span>');
	}
});
