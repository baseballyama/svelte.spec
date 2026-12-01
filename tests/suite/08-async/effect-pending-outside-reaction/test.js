import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.pending.outside'],
	description: 'Calling $effect.pending() outside an effect or derived (here, in an event handler) throws effect_pending_outside_reaction (client only: event handlers do not run on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	runtimeError: 'effect_pending_outside_reaction',

	test({ target }) {
		const [button] = target.querySelectorAll('button');
		button.click();
	}
});
