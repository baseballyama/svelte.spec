import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.key.duplicate'],
	description: 'In development mode, duplicate keys throw each_key_duplicate when the block is hydrated (server rendering does not evaluate keys)',
	kind: 'runtime',
	modes: ['hydrate', 'server'],
	compileOptions: { dev: true },
	runtimeError: { hydrate: 'each_key_duplicate' },
	ssrHtml: '<span>x</span><span>y</span><span>x</span>'
});
