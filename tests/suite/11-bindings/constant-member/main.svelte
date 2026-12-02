<script>
	const obj = $state({ foo: 'bar' });
</script>

<input bind:value={obj.foo} />
