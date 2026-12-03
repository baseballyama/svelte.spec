import { defineTest } from '#harness';

const b = '<button>increment</button><button>shift</button>';

export default defineTest({
	spec: ['async.pending.initial', 'async.pending.destroyed-work', 'async.expr.destroyed'],
	description: 'When the branch of an if block inside a boundary that shows its pending snippet is switched before the branch has settled, the work of the removed branch is withdrawn and the boundary waits for the work of the new branch instead; the removed branch settling later changes nothing (ported from the reference sample async-block-destroy-during-init; client only: the server does not update)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	html: `${b}<p>loading...</p>`,

	async test({ assert, target, tick }) {
		const [increment, shift] = target.querySelectorAll('button');

		increment.click();
		await tick();
		assert.htmlEqual(target.innerHTML, `${b}<p>loading...</p>`);

		// settles the run of the removed branch: ignored
		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, `${b}<p>loading...</p>`);

		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, `${b}<p>false</p><p>1</p>`);
	}
});
