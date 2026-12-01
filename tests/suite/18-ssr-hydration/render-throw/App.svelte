<script>
	let { fail } = $props();
	if (fail) throw new Error('boom');
</script>

<p>ok</p>
