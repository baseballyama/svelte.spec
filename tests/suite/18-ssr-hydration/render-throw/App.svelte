<script>
	let { fail } = $props();
	if (fail) throw (globalThis.__ssr18_boom = new Error('boom'));
</script>

<p>ok</p>
