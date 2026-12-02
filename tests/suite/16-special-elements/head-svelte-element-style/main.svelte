<script>
	let css = $state('body { color: red; }');
</script>

<svelte:head>
	<svelte:element this="style" type="text/css">{css}</svelte:element>
</svelte:head>
<button onclick={() => (css = 'body { color: blue; }')}>blue</button>
