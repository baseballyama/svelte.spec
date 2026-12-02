import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.bound.read', 'bindable.bound.write'],
	description: 'With experimental.async, a bindable prop declared after a top-level await reads the bound value and writes back to the parent (ported from runtime-runes/async-bindable-prop)',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>update</button><span>initial</span><p>initial</p>',

	async test({ target, assert, tick }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>update</button><span>initial</span><p>initial</p>');
		target.querySelector('button').click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>update</button><span>updated</span><p>updated</p>');
	}
});
