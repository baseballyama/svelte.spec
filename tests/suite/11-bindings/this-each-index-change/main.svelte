<script>
	let items = $state(['a', 'b']);
	let els = $state({});
</script>

{#each items as item, i (item)}
	<span bind:this={els[i]}>{item}</span>
{/each}
<button onclick={() => items.shift()}>shift</button>
<output>{Object.keys(els).map((k) => k + ':' + (els[k] ? els[k].textContent : String(els[k]))).join(',')}</output>
