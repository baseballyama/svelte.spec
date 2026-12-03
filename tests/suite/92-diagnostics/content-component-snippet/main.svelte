<script>
	import Widget from "./Widget.svelte";
</script>

<h1><Widget /></h1>
<button><Widget /></button>
<h2>{#snippet s()}{/snippet}</h2>
<a href="/x">{#snippet s()}{/snippet}</a>
