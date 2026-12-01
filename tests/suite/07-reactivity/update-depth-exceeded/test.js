import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.depth-exceeded'],
	description: 'Effects that keep invalidating each other without end make the flush throw effect_update_depth_exceeded (client only)',
	kind: 'runtime',
	modes: ['client'],
	runtimeError: 'effect_update_depth_exceeded'
});
