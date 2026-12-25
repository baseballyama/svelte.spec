<script module>
	export let x = $state({ n: 1 });
</script>

{#each [1] as i}{#if i}<button onclick={() => (x = i)}>x</button>{/if}{/each}
