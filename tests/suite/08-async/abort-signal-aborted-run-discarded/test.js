import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.abort.discard-outcome'],
	description: 'Once the abort signal of a run has been aborted (the expression was evaluated again in a later batch), the run is obsolete: its rejection never reaches the failed snippet and its fulfillment is never shown, even if it settles before the run that replaced it (client only: the server does not re-evaluate expressions)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs }) {
		await tick();
		const [increment, reject, resolve_obsolete, resolve] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, '<p>0: 0</p>');

		increment.click();
		await tick();
		increment.click();
		await tick();
		assert.deepEqual(logs.splice(0), ['aborted 0', 'aborted 1']);

		reject.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>0: 0</p>');
		resolve.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>2: 2</p>');

		increment.click();
		await tick();
		increment.click();
		await tick();
		assert.deepEqual(logs.splice(0), ['aborted 2', 'aborted 3']);

		resolve_obsolete.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>2: 2</p>');
		resolve.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>4: 4</p>');
	}
});
