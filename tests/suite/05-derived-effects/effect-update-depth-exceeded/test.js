import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.update-depth"],
	description: "An effect that keeps invalidating itself makes the flush throw effect_update_depth_exceeded (client only)",
	kind: 'runtime',
	modes: ['client'],
	runtimeError: 'effect_update_depth_exceeded'
});
