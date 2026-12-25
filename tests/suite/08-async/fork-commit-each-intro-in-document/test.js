import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.fn.timing', 'async.fork.commit'],
	description: 'When a fork is committed that selects an item of an each block that was removed from the document after the fork was created, the transition function of its intro is called after the element has been inserted into the document again',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs }) {
		const [fork, hide, commit] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		logs.length = 0;

		fork.click();
		await tick();
		hide.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>2</p>');
		assert.deepEqual(logs, []);

		commit.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>1</p><p>2</p>');
		assert.deepEqual(logs, ['1 true']);
	}
});
