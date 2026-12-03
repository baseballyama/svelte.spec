<script>
	import './window-globals.js';
	import Child from './Child.svelte';
	let show = $state(true);
	let y = $state(-1);
	let x = $state(-1);
	let online = $state('unknown');
</script>

{#if show}<Child bind:y bind:x bind:online />{/if}
<button onclick={() => (show = false)}>hide</button>
<output>{x} {y} {online}</output>
