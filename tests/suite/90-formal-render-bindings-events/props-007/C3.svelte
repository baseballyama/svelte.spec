<script>
	let { value = $bindable(), reg } = $props();
	reg(3, (v) => (value = v));
</script>

<output>{JSON.stringify(value)}</output>

