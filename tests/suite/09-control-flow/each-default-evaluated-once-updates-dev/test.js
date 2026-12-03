import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.context-pattern.default-once', 'each.unkeyed.positional'],
	compileOptions: { dev: true },
	description: 'In development mode, a default value of the context pattern is not evaluated again when unrelated state read by the item content changes; it is evaluated once more for each item that is bound to a new element value (a replaced element, and in an unkeyed block both positions after a reverse)',
	kind: 'runtime',
	html: '<button>other</button><button>replace</button><button>reverse</button><output><div>dd0</div><div>dd0</div></output><p>2</p>',

	test({ target, assert, flushSync }) {
		const [other, replace, reverse] = target.querySelectorAll('button');
		const p = target.querySelector('p');

		other.click();
		flushSync();
		assert.htmlEqual(target.querySelector('output').innerHTML, '<div>dd1</div><div>dd1</div>');
		assert.equal(p.textContent, '2');

		other.click();
		flushSync();
		assert.equal(p.textContent, '2');

		replace.click();
		flushSync();
		assert.htmlEqual(target.querySelector('output').innerHTML, '<div>dd2</div><div>dd2</div>');
		assert.equal(p.textContent, '3');

		reverse.click();
		flushSync();
		assert.htmlEqual(target.querySelector('output').innerHTML, '<div>dd2</div><div>dd2</div>');
		assert.equal(p.textContent, '5');

		other.click();
		flushSync();
		assert.equal(p.textContent, '5');
	}
});
