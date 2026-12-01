import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.key.volatile', 'each.key.duplicate'],
	description: 'The volatility check of every element runs before the duplicate check: a duplicate at an earlier index and a volatile key at a later index give each_key_volatile (development mode, client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	runtimeError: 'each_key_volatile'
});
