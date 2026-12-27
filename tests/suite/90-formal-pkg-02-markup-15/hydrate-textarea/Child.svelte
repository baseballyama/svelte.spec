<script>
	let { v } = $props();
</script>

<textarea value={v}></textarea><textarea value="a{v}b" title={v}></textarea><textarea value="static" title={v}></textarea><textarea>text</textarea>
