<script>
	const p = Promise.resolve(1);
	
</script>

<button onclick={async () => { const x = $derived(await p); return () => x; }}>x</button>
