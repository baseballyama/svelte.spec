import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.shadowed"],
	description: "Parameters named $derived and $effect shadow the runes, and $state/$effect refer to store subscriptions of imported stores named state and effect; nothing is a rune and nothing is reactive (port of runtime-runes/not-actual-runes)",
	kind: 'runtime',
	html: '<p>1 4 0</p><button>not reactive</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>1 4 0</p><button>not reactive</button>');
	}
});
