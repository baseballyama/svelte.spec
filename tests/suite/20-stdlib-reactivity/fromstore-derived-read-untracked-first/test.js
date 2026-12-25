import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.store.fromstore.untracked', 'lib.store.fromstore.reactive'],
	description: 'A derived that creates a fromStore object and reads current, read first outside any reaction (an untracked read) and then by the template, re-runs when the store changes (ported from runtime-runes/effect-tracking-unowned)',
	kind: 'runtime',
	isolate: true, // the reference loops forever when an earlier test of the worker left a batch behind
	html: '<p>previous</p><p>previous message</p><button>change</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>new</p><p>new message</p><button>change</button>');
	}
});
