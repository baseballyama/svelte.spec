<script>
	export let switches;
</script>

{#each switches as s}
	<button on:click={() => (s.on = !s.on)}>{s.on}</button>
{/each}
<p>on: {switches.filter((s) => s.on).length}</p>
