import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.deps.sync'],
	description: 'A state read by the teardown of a $effect.pre, while a block re-creation destroys it and a new action writes that state, is not a dependency of any effect; the flush settles instead of looping (svelte sample effect-untrack-teardown). Actions and effects only run on the client',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<div>test</div>',
	test({ assert, target, flushSync }) {
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div>test</div>');
	}
});
