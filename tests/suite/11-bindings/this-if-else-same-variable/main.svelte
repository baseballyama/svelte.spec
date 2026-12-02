<script>
	let x = $state(true);
	let foo = $state();
</script>

{#if x}
	<canvas bind:this={foo} data-x="true"></canvas>
{:else}
	<canvas bind:this={foo} data-x="false"></canvas>
{/if}
<button onclick={() => (x = !x)}>toggle</button>
<output>{foo === null ? 'null' : foo?.dataset.x}</output>
