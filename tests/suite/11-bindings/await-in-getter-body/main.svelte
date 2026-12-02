<script>
	let v = $state('');
</script>

<input bind:value={async () => await Promise.resolve(v), (x) => (v = x)} />
