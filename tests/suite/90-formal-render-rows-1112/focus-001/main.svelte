<script>
	let v = $state('');
	globalThis.__get = () => v;
</script>

<input bind:value={() => v, (x) => (v = x.toUpperCase())} />
