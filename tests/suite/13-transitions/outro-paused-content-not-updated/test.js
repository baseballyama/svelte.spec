import { defineTest } from '#harness';
import { uninstallInert } from './inert.js';

// ported from svelte/tests/runtime-runes/samples/if-nested-template
export default defineTest({
	spec: ['transition.outro.inert', 'transition.outro.resume', 'reactivity.effect.paused-not-run', 'reactivity.effect.resume'],
	description: 'Content being removed with an outro is inert and is not updated when state it reads changes in the same batch (its expressions, which would now throw, are not evaluated); when it is selected again it is brought up to date, and a nested block whose condition became falsy is removed',
	kind: 'runtime',
	html: '<div>123 123</div><button>both falsy</button><button>outer truthy</button>',

	testServer() {
		uninstallInert();
	},

	test({ target, assert, flushSync, logs }) {
		try {
			const [hide, show] = target.querySelectorAll('button');
			const [div] = target.querySelectorAll('div');
			assert.deepEqual(logs, ['123']);

			hide.click();
			flushSync();
			assert.htmlEqual(div.innerHTML, '123 123');
			assert.equal(div.inert, true);

			show.click();
			flushSync();
			assert.equal(target.querySelector('div'), div);
			assert.htmlEqual(div.innerHTML, '');
			assert.equal(div.inert, false);
			assert.deepEqual(logs, ['123']);
		} finally {
			uninstallInert();
		}
	}
});
