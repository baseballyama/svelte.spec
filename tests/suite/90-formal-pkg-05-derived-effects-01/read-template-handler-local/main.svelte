<script>
	let d = $derived(1);
</script>

<button onclick={() => { let v = $derived(d); console.log(v, d); }}>x</button>
