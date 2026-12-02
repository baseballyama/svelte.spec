<script>
	let values = $state({ inner: [] });
</script>

<input type="checkbox" value="first" bind:group={values.inner} />
<input type="checkbox" value="second" bind:group={values.inner} />
<button onclick={() => (values = { inner: undefined })}>undefined</button>
<output>{JSON.stringify(values.inner)}</output>
