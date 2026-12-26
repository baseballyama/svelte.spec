<script>
	let { f, v } = $props();
</script>

<p on={f} onclick={f} onfoo="{f}" onBar={f} data-a={v}></p>
<svg><g onclick={f} onFoo={f} data-a={v}></g></svg>
