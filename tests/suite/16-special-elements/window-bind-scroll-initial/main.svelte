<script>
	import './window-globals.js';
	import { spy_scroll } from './scroll-spy.js';
	// $effect.pre in the instance script runs when it is created, before the template
	// (and so the bindings) are created: the spy is in place before the bindings run.
	$effect.pre(() => {
		return spy_scroll();
	});
	let y = $state(50);
	let x = $state(60);
</script>

<svelte:window bind:scrollY={y} bind:scrollX={x} />
<output>{x} {y}</output>
