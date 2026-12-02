<script>
	let css = $state('.c { color: red; }');
</script>

<svelte:head>
	<svelte:element this="style" type="text/css">{css}</svelte:element>
</svelte:head>

<button onclick={() => (css = '.c { color: blue; }')}>change</button>
<p class="c">content</p>
