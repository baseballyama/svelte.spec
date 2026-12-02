import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.effect-pending.count', 'async.effect-pending.reactive', 'async.batch.new-content'],
	description: 'Suspended scripts of nested components created by an update count for $effect.pending(), including the script of a grandchild that starts only after its parent resumes; the content appears when the last one completes',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	html: '<button>show</button><button>resolve</button>',

	async test({ assert, target, tick }) {
		const [show, resolve] = target.querySelectorAll('button');
		const head = '<button>show</button><button>resolve</button>';

		show.click();
		await tick();
		assert.htmlEqual(target.innerHTML, head + '<p>pending...</p>');

		resolve.click();
		await tick();
		assert.htmlEqual(target.innerHTML, head + '<p>pending...</p>');

		resolve.click();
		await tick();
		assert.htmlEqual(target.innerHTML, head + '<p>foo: foo</p><p>bar: bar</p>');
	}
});
