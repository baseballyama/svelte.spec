import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.depth-exceeded', 'reactivity.set.self-invalidation'],
	description: 'An effect that reads and writes a deeply nested property of a state proxy (value.a.b.c += 1) invalidates itself in every run, so the flush throws effect_update_depth_exceeded (ported from the signals test "schedules rerun when updating deeply nested value"; client and hydrate: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	runtimeError: 'effect_update_depth_exceeded'
});
