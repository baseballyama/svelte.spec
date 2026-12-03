import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.intro.async', 'transition.intro.hydrate-option', 'transition.intro.mount-option'],
	description: 'With experimental.async, the elements of the initial render of components with a top-level await or a template await play their intros on mount (intro true by default) once shown, and play none on hydrate (intro false by default), although they are shown after mount or hydrate has returned',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<div class="script">script</div><p class="script-local"></p><p class="script-global"></p><div class="template">template</div><p class="template-local"></p><p class="template-global"></p>',

	async test({ target, assert, tick, logs, mode }) {
		await new Promise((r) => setTimeout(r, 30));
		await tick();
		assert.htmlEqual(
			target.innerHTML,
			'<div class="script">script</div><p class="script-local"></p><p class="script-global"></p><div class="template">template</div><p class="template-local"></p><p class="template-global"></p>'
		);
		assert.deepEqual(
			[...logs].sort(),
			mode === 'client' ? ['intro script-global', 'intro script-local', 'intro template-global', 'intro template-local'] : []
		);
	}
});
