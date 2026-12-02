<script>
	let n = $state(1);
	const v = $derived(await Promise.resolve(n * 2));
	const doubled = $derived(v * 2);

	$inspect(v).with((type, value) => console.log('v', type, value));
	$inspect(doubled).with((type, value) => console.log('doubled', type, value));
</script>

<button onclick={() => n++}>{v}</button>
