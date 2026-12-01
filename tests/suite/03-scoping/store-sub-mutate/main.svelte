<script>
	const value = { count: 1 };
	let last;
	const s = {
		subscribe(fn) {
			fn(value);
			return () => {};
		},
		set(v) {
			console.log('set', v === value, v.count);
		}
	};
</script>

<button onclick={() => console.log('result', ($s.count += 1))}>go</button>
