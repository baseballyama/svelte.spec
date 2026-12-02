<script>
	let { resolve } = $props();
	const bar = await new Promise((r) => resolve.push(() => r('bar')));
</script>

<p>bar: {bar}</p>
