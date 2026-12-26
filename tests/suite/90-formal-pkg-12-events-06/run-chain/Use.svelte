<script>
	let { onclick, onping } = $props();
</script>

<div id="c" onclick={onping}>
	{typeof onclick === 'function' ? 'function' : String(onclick)}
</div>
