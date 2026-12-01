<script>
	let a = $state(true);
	let b = $state();
	let c = $state(0);
</script>

<input type="checkbox" bind:checked={a} />
<input type="checkbox" bind:checked={b} />
<input type="checkbox" bind:checked={c} />
<button onclick={() => { a = false; c = 'yes'; }}>toggle</button>
<output>{String(a)} {String(b)} {String(c)}</output>
