import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.class-field'],
	description: 'Private derived fields read through getters (via this or an alias of this), one of which reads a plain field set in the constructor, are reactive (svelte sample class-state-derived-private)',
	kind: 'runtime',
	html: '<button>0</button><p>doubled: 0</p><p>tripled: 0</p>',
	test({ assert, target, flushSync }) {
		const btn = target.querySelector('button');
		btn.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><p>doubled: 2</p><p>tripled: 3</p>');
		btn.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>2</button><p>doubled: 4</p><p>tripled: 6</p>');
	}
});
