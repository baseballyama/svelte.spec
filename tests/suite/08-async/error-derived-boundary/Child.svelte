<script>
	let { fail } = $props();

	let value = $derived(await (fail ? Promise.reject(new Error('derived')) : Promise.resolve('ok')));
</script>

<p>{value}</p>
