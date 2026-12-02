import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.script.suspend', 'async.script.effects-after-await'],
	description: 'Props declared after a top-level await, including a bindable prop, receive the values of the parent and write back through the binding',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>update</button> initial <p>initial</p>',

	async test({ assert, target, tick }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>update</button> initial <p>initial</p>');

		target.querySelector('button')?.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>update</button> updated <p>updated</p>');
	}
});
