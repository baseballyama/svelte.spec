<script>
	let name = $state('world');
</script>

<svelte:head>
	<title>Hello {name}!</title>
</svelte:head>
<button onclick={() => (name = 'there')}>change</button>
