import { defineTest } from '#harness';

export default defineTest({
spec: ['source.module.state-sharing', 'source.module.evaluation'],
	description: 'State exported by a Svelte module is shared by every importer',
	kind: 'runtime',
	html: '<button>0</button><button>0</button>',

	test({ target, assert, flushSync }) {
		const [a] = target.querySelectorAll('button');
		a.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><button>1</button>');
	}
});
