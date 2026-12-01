import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.expr.await-block'],
	description: 'In {#await await expr}, the async expression is the operand of the await block and is not waited on: the pending branch is shown while it runs, on creation and on every update, and other content of the update is not held back',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	html: '<button>+</button><button>shift</button><span>1</span><p>loading</p>',

	async test({ assert, target, tick }) {
		const [inc, shift] = target.querySelectorAll('button');
		const b = '<button>+</button><button>shift</button>';

		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, `${b}<span>1</span><p>then 1</p>`);

		inc.click();
		await tick();
		assert.htmlEqual(target.innerHTML, `${b}<span>2</span><p>loading</p>`);

		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, `${b}<span>2</span><p>then 2</p>`);
	}
});
