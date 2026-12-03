import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.depth-limit', 'reactivity.inv.termination'],
	description: 'Mounting 2000 components whose effects each read a derived completes without effect_update_depth_exceeded: the limit counts repeated re-runs, not effects (ported from the svelte sample 1000-reading-derived-effects)',
	kind: 'runtime',
	html: '<p>done</p>'
});
