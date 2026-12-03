import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.shadowing', 'scope.fragment'],
	description: 'A snippet that is not at the top level shadows an instance binding of the same name inside its fragment; outside the fragment the name denotes the instance binding, initially and after it changes (reference defect on the server and in hydrate mode: the server output declares s twice, see the NOTE under scope.shadowing; nested-snippet-shadows-instance-if-block covers the same rule in an if branch)',
	kind: 'runtime',
	html: '<button>inc</button><div>a function</div><p>1</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><div>a function</div><p>2</p>');
	}
});
