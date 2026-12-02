import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.top-level-snippet-shadows-module', 'scope.top-level-namespace', 'scope.top-level-snippet'],
	description: "A top-level snippet that reads instance state may have the name of an instance import and shadows it, in the instance script (top level and function) and in the template, initially and after the state changes",
	kind: 'runtime',
	html: '<p>snippet 1</p><i>function</i><b>function</b><u>function</u><button>inc</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>snippet 2</p><i>function</i><b>function</b><u>function</u><button>inc</button>');
	}
});
