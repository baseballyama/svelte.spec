import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.update-depth"],
	description: "Two effects that keep invalidating each other make the flush throw effect_update_depth_exceeded (client only)",
	kind: 'runtime',
	modes: ['client'],
	runtimeError: 'effect_update_depth_exceeded'
});
