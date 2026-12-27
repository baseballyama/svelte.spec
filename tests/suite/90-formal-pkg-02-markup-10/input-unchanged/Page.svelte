<script>
	let { v } = $props();
</script>

<input {...{ value: null, title: v }}>
<input {...{ value: 'a', title: v }}>
<input type="checkbox" {...{ checked: null, title: v }}>
<input type="checkbox" {...{ checked: true, title: v }}>
<textarea {...{ value: null, title: v }}></textarea>
