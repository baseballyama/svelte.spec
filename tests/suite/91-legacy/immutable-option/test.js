import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.immutable.equality'],
	description: 'With the immutable compile option, assigning the same object does not invalidate the variable',
	kind: 'runtime',
	compileOptions: { immutable: true },
	warnings: ['options_deprecated_immutable'],
	modes: ['client', 'hydrate'],
	html: '<button>same</button><button>new</button><p>1</p>',
	test({ target, assert, flushSync, logs }) {
		const [same, fresh] = target.querySelectorAll('button');
		same.click();
		flushSync();
		assert.deepEqual(logs, [['obj', 1]]);
		assert.htmlEqual(target.innerHTML, '<button>same</button><button>new</button><p>1</p>');
		fresh.click();
		flushSync();
		assert.deepEqual(logs, [['obj', 1], ['obj', 3]]);
		assert.htmlEqual(target.innerHTML, '<button>same</button><button>new</button><p>3</p>');
	}
});
