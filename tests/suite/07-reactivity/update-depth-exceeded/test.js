import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.depth-exceeded', 'reactivity.inv.termination'],
	description: 'Effects that keep invalidating each other without end make the flush throw effect_update_depth_exceeded (client and hydrate: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	runtimeError: 'effect_update_depth_exceeded'
});
