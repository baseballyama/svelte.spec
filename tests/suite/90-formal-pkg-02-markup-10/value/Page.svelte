<script>
	let { v, n } = $props();
</script>

<input {...{ value: v }}>
<input type="number" {...{ value: v }}>
<textarea {...{ value: v }}></textarea>
<progress {...{ value: n, max: 9 }}></progress>
<input {...{ value: v, defaultValue: 'd' }}>
