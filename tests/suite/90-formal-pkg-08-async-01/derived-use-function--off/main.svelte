<script>
	const p = Promise.resolve(1);
	const f = () => {};
</script>

<p use:f={async () => { const x = $derived(await p); return () => x; }}>x</p>
