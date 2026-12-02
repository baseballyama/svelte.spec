<script>
	export let n = 0;
</script>

<div><slot name="title">no title</slot><slot item={n * 2}>fallback</slot></div>
