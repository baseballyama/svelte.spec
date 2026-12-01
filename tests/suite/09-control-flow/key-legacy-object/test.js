import { defineTest } from '#harness';

export default defineTest({
	spec: ['key.legacy-object'],
	description: 'In legacy mode the content of a key block whose key is a non-null object is recreated each time the block runs again; a function key and a primitive key that stay the same keep the content',
	kind: 'runtime',
	compileOptions: { runes: false },
	html: '<button>mutate</button><button>reassign</button><button>fn</button><button>n</button><p><span>1</span></p><p><span>f</span></p><p><span>1</span></p>',

	test({ target, assert, flushSync }) {
		const [mutate, reassign, fnButton, nButton] = target.querySelectorAll('button');
		const [p1, p2, p3] = target.querySelectorAll('p');
		const s1 = p1.querySelector('span');
		const s2 = p2.querySelector('span');
		const s3 = p3.querySelector('span');

		mutate.click();
		flushSync();
		assert.htmlEqual(p1.innerHTML, '<span>2</span>');
		assert.notEqual(p1.querySelector('span'), s1);

		const s1b = p1.querySelector('span');
		reassign.click();
		flushSync();
		assert.notEqual(p1.querySelector('span'), s1b);

		fnButton.click();
		flushSync();
		assert.equal(p2.querySelector('span'), s2);

		nButton.click();
		flushSync();
		assert.equal(p3.querySelector('span'), s3);
	}
});
