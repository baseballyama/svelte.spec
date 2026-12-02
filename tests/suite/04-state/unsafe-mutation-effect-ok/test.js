import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.unsafe-mutation.effect-ok"],
	description: "Writing state in $effect, $effect.pre and event handlers does not throw state_unsafe_mutation (the server runs no effects)",
	kind: 'runtime',
	html: '<button>1 2 3</button>',
	ssrHtml: '<button>0 0 0</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>2 3 4</button>');
	}
});
