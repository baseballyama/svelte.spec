<script>
	let n = $state(1);
	let d = $derived(n * 2);
</script>

<input type="number" bind:value={d} />
<button onclick={() => n++}>inc</button>
<output>{n} {d}</output>
