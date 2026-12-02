import { defineTest } from '#harness';

export default defineTest({
	spec: ['key.change', 'key.same', 'key.legacy-object', 'key.server'],
	description: 'In legacy mode, a key block with a primitive key recreates its content when the key changes, and keeps it when other state changes or the same primitive is assigned again',
	kind: 'runtime',
	compileOptions: { runes: false },
	html: '<button>key</button><button>other</button><button>same string</button><p><span>1:0</span></p><p><b>a:0</b></p>',

	test({ target, assert, flushSync }) {
		const [key, other, same] = target.querySelectorAll('button');
		const span = target.querySelector('span');
		const b = target.querySelector('b');

		other.click();
		same.click();
		flushSync();
		assert.equal(target.querySelector('span'), span);
		assert.equal(target.querySelector('b'), b);
		assert.htmlEqual(span.outerHTML, '<span>1:1</span>');
		assert.htmlEqual(b.outerHTML, '<b>a:1</b>');

		key.click();
		flushSync();
		assert.notEqual(target.querySelector('span'), span);
		assert.htmlEqual(target.querySelector('span').outerHTML, '<span>2:1</span>');
		assert.equal(target.querySelector('b'), b);
	}
});
