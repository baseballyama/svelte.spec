<script>
	let v = $state("ab");
	const calls = (globalThis.__calls = []);
	globalThis.__get = () => v;
</script>

<input
	bind:value={() => v,
		(x) => {
			calls.push(x);
			((x) => (v = x.toUpperCase()))(x);
		}}
/>
