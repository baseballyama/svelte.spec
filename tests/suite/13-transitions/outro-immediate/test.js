import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.outro.immediate', 'transition.outro.local', 'transition.outro.in-only'],
	description: 'Content without outros to play (only in: directives and local transitions of nested blocks) is removed during the flush that removes it',
	kind: 'runtime',
	html: '<button>toggle</button><p></p><span></span>',

	test({ target, assert, flushSync, logs }) {
		const [toggle] = target.querySelectorAll('button');
		toggle.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button>');
		assert.deepEqual(logs, []);
	}
});
