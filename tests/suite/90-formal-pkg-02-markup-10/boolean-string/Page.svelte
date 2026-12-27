<script>
	let { v } = $props();
</script>

<input {...{ disabled: v, readonly: v }} required="">
<button disabled={v} {...{ title: 't' }}>b</button>
<input {...{ disabled: false }} disabled="">
