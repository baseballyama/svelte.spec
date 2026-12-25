<script>
	let { value = 'fallback', plain } = $props();
</script>

<button onclick={() => { value = 'local'; plain = 'local'; }}>assign</button>
<p>{value} {plain}</p>
