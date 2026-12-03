import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.let.children-invalid', 'legacy.fragment.default', 'legacy.slot.interop-children'],
	description: 'Near miss: a svelte:fragment of the default slot without let: directives provides a children snippet that a runes-mode child can render',
	kind: 'runtime',
	html: '<div><button>1</button></div>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div><button>2</button></div>');
	}
});
