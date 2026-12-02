import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.read.value', 'props.fallback.undefined'],
	description: 'With experimental.async, props passed by a parent whose script awaits are read by the child (ported from runtime-runes/async-static-prop-after-await)',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<span>value fb</span><div class="value"></div>',

	async test({ target, assert, tick }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '<span>value fb</span><div class="value"></div>');
	}
});
