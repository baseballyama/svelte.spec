<script module>
	let x = $state({ n: 1 });
	export { x as y };
</script>

{#each [1] as i}{#if i}<button onclick={() => (x = i)}>x</button>{/if}{/each}
