<script>
	let { o, c } = $props();
</script>

<input {...o}>
<input {...o} defaultValue="s">
<input type="checkbox" {...c}>
<input type="checkbox" {...c} defaultChecked={true}>
<input {...{ value: undefined, defaultValue: 'u' }}>
<input {...{ defaultValue: 'n', value: null }}>
<input type="checkbox" {...{ defaultChecked: true, checked: undefined }}>
<input type="checkbox" {...{ defaultChecked: true, checked: null }}>
<textarea {...{ defaultValue: 't', value: o.value }}></textarea>
