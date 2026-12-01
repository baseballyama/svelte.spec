<script>
	let items = $state(['a', 'b', 'c']);
	let els = $state([]);
</script>

{#each items as item, i (item)}
	<span bind:this={els[i]}>{item}</span>
{/each}
<button onclick={() => items.reverse()}>reverse</button>
<output>{els.map((e) => (e ? e.textContent : String(e))).join(',')}</output>
