<script>
	let n = $state('a');
	let d = $derived(n.toUpperCase());
</script>

<input bind:value={d} />
<button onclick={() => (n = 'b')}>reset</button>
<p>{d}</p>
