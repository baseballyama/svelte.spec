import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.top-level-snippet-shadows-module', 'scope.top-level-snippet'],
	description: "A top-level snippet that reads instance state shadows a module-script binding of the same name, in a function of the instance script and in the template, initially and after the state changes",
	kind: 'runtime',
	html: '<p>snippet 1</p><b>function</b><u>function</u><button>inc</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>snippet 2</p><b>function</b><u>function</u><button>inc</button>');
	}
});
