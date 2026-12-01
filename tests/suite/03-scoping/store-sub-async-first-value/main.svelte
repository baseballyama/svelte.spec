<script>
	let emit;
	const s = {
		subscribe(fn) {
			emit = fn;
			return () => {};
		}
	};
</script>

<button onclick={() => emit('later')}>emit</button>
<p>{String($s)}</p>
