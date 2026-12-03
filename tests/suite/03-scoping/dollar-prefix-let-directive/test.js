import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.dollar.unchecked', 'scope.shadowing'],
	description: 'let: directive names may start with $, both as the directive name (let:$x reads the slot prop $x) and in the pattern (let:y={$y}); inside the component, $x denotes the slot value and not the store subscription, initially and after an update (legacy mode)',
	kind: 'runtime',
	warnings: [],
	html: '<button>inc</button><p>1</p><p>10</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p>2</p><p>20</p>');
	}
});
