<script>
	let { value = $bindable(), reg } = $props();
	reg(1, (v) => (value = v));
</script>

<output>{JSON.stringify(value)}</output>

