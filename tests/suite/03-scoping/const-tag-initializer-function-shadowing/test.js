import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.shadowing', 'scope.expr.scope'],
	description: 'Names declared inside a function in a {@const} initializer shadow the {@const} name, the each item and instance bindings only inside that function',
	kind: 'runtime',
	html: '<p>1</p><p>3,6</p><p>2</p><p>3,6</p><button>x</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>1</p><p>5,10</p><p>2</p><p>5,10</p><button>x</button>');
	}
});
