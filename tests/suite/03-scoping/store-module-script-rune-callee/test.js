import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.module-script-rune-callee', 'store.sub.module-script', 'store.sub.rune-conflict'],
	description:
		'In runes mode a call of $state in the module script is the rune, although state is imported (client only: the count is module state)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { runes: true },
	html: '<button>0</button>',
	warnings: ['store_rune_conflict'],
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button>');
	}
});
