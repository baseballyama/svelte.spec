<script>
	let v = $state(1);
	const calls = (globalThis.__calls = []);
	globalThis.__get = () => v;
</script>

<input type="number"
	bind:value={() => v,
		(x) => {
			calls.push(x);
			((x) => (v = x === null ? null : Math.min(x, 10)))(x);
		}}
/>
