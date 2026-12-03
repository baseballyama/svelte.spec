import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.class-field'],
	description: 'A $derived.by class field that reads a state field of the instance through this is updated when the state field changes (svelte sample class-state-derived-fn)',
	kind: 'runtime',
	html: '<button>0</button><p>doubled: 0</p>',
	test({ assert, target, flushSync }) {
		const btn = target.querySelector('button');
		btn.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><p>doubled: 2</p>');
		btn.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>2</button><p>doubled: 4</p>');
	}
});
