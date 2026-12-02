import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.resolution'],
	description: "The scope of a for (let ...) or block declaration in a function ends at the statement: a later assignment in the same function updates the outer binding, in the script and in a template arrow (legacy mode)",
	kind: 'runtime',
	compileOptions: { runes: false },
	html: '<button>script</button><button>template</button><p>x: 0</p>',

	test({ target, assert, flushSync }) {
		const [a, b] = target.querySelectorAll('button');
		a.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>script</button><button>template</button><p>x: 42</p>');
		b.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>script</button><button>template</button><p>x: 43</p>');
	}
});
