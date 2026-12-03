import { defineTest } from '#harness';

export default defineTest({
	spec: ['decl.derived', 'decl.runes'],
	description: 'A declaration tag initialized with $derived.by declares a derived that updates when its dependencies change; $state.raw is allowed as an initializer',
	kind: 'runtime',
	html: '<button>inc</button><p>2 raw</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p>4 raw</p>');
	}
});
