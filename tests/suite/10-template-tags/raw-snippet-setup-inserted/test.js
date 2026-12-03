import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.raw.setup', 'snippet.raw.getters'],
	description: 'setup is called with the element already inserted between its siblings (whether the branch is connected to the document at that time is not specified, so it is not checked); an effect that setup creates after the component has mounted tracks the getter and is destroyed with the rendered snippet. The snippet is rendered only after mount, so hydrate mode runs the same test; server mode checks only the HTML',
	kind: 'runtime',
	html: '<button>inc</button><button>toggle</button>',

	test({ target, assert, flushSync, logs }) {
		const [inc, toggle] = target.querySelectorAll('button');
		toggle.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><button>toggle</button><div><i>a</i><b>x</b><u>z</u></div>');
		inc.click();
		flushSync();
		toggle.click();
		flushSync();
		inc.click();
		flushSync();
		assert.deepEqual(logs, ['setup I U', 'effect 1', 'effect 2']);
	}
});
