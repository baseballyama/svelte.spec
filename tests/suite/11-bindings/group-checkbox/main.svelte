<script>
	let picked = $state(['c']);
</script>

<input type="checkbox" bind:group={picked} value="a" />
<input type="checkbox" bind:group={picked} value="b" />
<input type="checkbox" bind:group={picked} value="c" />
<button onclick={() => (picked = ['a', 'b'])}>ab</button>
<button onclick={() => (picked = null)}>null</button>
<output>{JSON.stringify(picked)}</output>
