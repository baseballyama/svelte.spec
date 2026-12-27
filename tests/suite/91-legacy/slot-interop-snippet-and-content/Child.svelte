<script>
	export let item;
</script>

<div><slot name="item" x="1">fallback</slot></div>
<p>{typeof item}</p>
