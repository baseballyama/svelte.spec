import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.update-depth"],
	description: "Two effects that keep invalidating each other make the flush throw effect_update_depth_exceeded in the client runtime. Not in server mode: effects do not run on the server, so the server render succeeds and the error is raised when the client mounts or hydrates",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	runtimeError: 'effect_update_depth_exceeded'
});
