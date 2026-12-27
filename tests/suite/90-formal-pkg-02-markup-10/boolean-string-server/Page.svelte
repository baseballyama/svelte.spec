<script>
	let { o, v } = $props();
</script>

<input {...o} disabled="" autofocus="">
<input {...{ DISABLED: v, required: null }} readonly={v}>
<select {...{ title: 0 }}><option {...o} selected={v}>a</option></select>
<svg {...{ required: v }}><g disabled="" {...o}></g></svg>
