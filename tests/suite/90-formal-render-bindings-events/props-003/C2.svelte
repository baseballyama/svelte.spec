<script>
	let { value = $bindable(), reg } = $props();
	reg(2, (v) => (value = v));
</script>

<output>{JSON.stringify(value)}</output>

