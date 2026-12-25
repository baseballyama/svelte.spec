<script module>
	let s = $state(1);
	export { s };
</script>

{#each [1] as i}{#if i}<button onclick={() => { const f = () => (s = i); f(); }}>a</button>{/if}{/each}
