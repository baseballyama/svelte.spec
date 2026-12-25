<script>
	const d = $derived(1);
</script>

{d}
<button onclick={(d) => (d = 2)}>x</button>
