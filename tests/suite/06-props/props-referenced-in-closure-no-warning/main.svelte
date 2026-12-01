<script>
	let { a, b = a } = $props();
	const get = () => a;
	const d = $derived(a);
</script>

<p>{get()}{b}{d}{a}</p>
