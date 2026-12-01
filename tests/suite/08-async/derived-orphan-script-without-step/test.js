import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.derived.orphan'],
	description: 'A module function that creates an async derived, called from an instance script that has no top-level await (and is therefore not evaluated in steps), throws async_derived_orphan (client only: the server does not check this)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	runtimeError: 'async_derived_orphan',

	async test({ tick }) {
		await tick();
		await tick();
	}
});
