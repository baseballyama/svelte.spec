import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.wait', 'async.batch.commit', 'async.pending.not-for-updates', 'async.suspending.positions'],
	description: 'While the promise read by an attribute is replaced by a pending one, the element keeps its attribute value from before the change; it is updated when the new promise resolves',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	html: '<button>reset</button><button>a</button><button>b</button><output><p>pending</p></output>',

	async test({ assert, target, tick }) {
		const [reset, a, b] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');

		a.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p class="cool">hello</p>');
		const first = output.firstElementChild;

		reset.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p class="cool">hello</p>');
		assert.equal(output.firstElementChild, first);

		b.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p class="neat">hello</p>');
	}
});
