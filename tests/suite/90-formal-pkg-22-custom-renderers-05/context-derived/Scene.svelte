<svelte:options customRenderer="./a.js" />
<script>
	import { cells, handler } from './cells.svelte.js';
	import { fire } from './renderer.js';
	let { kind, reads, ops } = $props();
	let runs = 0;
	let error = null;
	/** Reads signals, then makes the renderer call the listener. */
	function caller() {
		runs += 1;
		for (const cell of reads) cells[cell].value;
		try {
			fire();
		} catch (e) {
			error = /[a-z]+_[a-z_]+/.exec(e.message)[0];
		}
	}
	const derived = $derived.by(() => (caller(), runs));
	if (kind === 'effect') $effect(caller);
	export function run() {
		if (kind === 'derived') derived;
		if (kind === 'none' && runs === 0) caller();
		return { runs, error };
	}
</script>
<box onping={handler(ops)}></box>
