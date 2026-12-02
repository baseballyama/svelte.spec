<script>
	let v = $state(0);
	const count = {
		get v() {
			return v;
		},
		set v(x) {
			v = Math.min(100, +x);
		}
	};
</script>

<input type="number" bind:value={count.v} />
<output>{count.v}</output>
