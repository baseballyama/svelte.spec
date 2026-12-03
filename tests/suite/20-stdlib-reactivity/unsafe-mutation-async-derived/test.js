import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.unsafe-mutation'],
	description: 'With experimental.async, writing a SvelteMap created outside an async derived while the derived evaluates its expression up to the first await throws and leaves the map unchanged, initially and when the derived is evaluated again; a write after the await is allowed (client only: the server variant has no reactions, so the write succeeds there)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ target, assert, tick }) {
		await tick();
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, 'threw 1 2');
		target.querySelector('button').click();
		await tick();
		assert.htmlEqual(output.innerHTML, 'threw 1 3');
	}
});
