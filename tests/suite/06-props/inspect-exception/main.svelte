<script>
	let object = $state({ inner: { value: 'a' } });

	$inspect(object.inner.value).with((type, value) => console.log(type, value));
</script>

<button onclick={() => (object = { inner: { value: 'b' } })}>replace</button>
<button onclick={() => (object = {})}>clear</button>
<button onclick={() => (object = { inner: { value: 'c' } })}>restore</button>
