<script>
	let { x, y, load } = $props();

	let a = $derived(await load('a', x));
	let b = $derived(await load('b', y));
</script>

<p>{a} {b}</p>
