import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.derived.orphan'],
	description: 'Creating an async derived outside component initialization (here, in a function called from an event handler) throws async_derived_orphan (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	runtimeError: 'async_derived_orphan',

	async test({ target, tick }) {
		target.querySelector('button').click();
		await tick();
	}
});
