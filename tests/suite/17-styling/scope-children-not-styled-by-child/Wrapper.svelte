<script>
	let { children, extra } = $props();
</script>

<p class="wrapper">w</p>
<div>{@render children()}{@render extra()}</div>

<style>
	p { color: blue; }
	div p { font-style: italic; }
	div > * { font-weight: bold; }
</style>
