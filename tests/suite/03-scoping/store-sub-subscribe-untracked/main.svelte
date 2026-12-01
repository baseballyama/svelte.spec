<script>
	let n = $state(0);
	const s = {
		subscribe(fn) {
			n;
			fn('v');
			return () => {};
		}
	};
	const d = $derived.by(() => {
		console.log('derived run');
		return $s;
	});
</script>

<button onclick={() => n++}>n</button>
<p>{d}</p>
