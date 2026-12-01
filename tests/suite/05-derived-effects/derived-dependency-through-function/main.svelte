<script>
	let n = $state(1);
	const get = () => n;
	let d = $derived(get() * 10);
</script>

<button onclick={() => n++}>inc</button>
<output>{d}</output>
