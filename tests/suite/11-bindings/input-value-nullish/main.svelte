<script>
	let a = $state(null);
	let b = $state();
</script>

<input bind:value={a} />
<input bind:value={b} />
<button onclick={() => { a = 'x'; b = 'y'; }}>set</button>
<button onclick={() => { a = undefined; b = null; }}>clear</button>
<output>{String(a)} {String(b)}</output>
