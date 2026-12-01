<script>
	let content = $state('one');
</script>

<svelte:head>
	<meta name="spec-test" {content} />
</svelte:head>
<button onclick={() => (content = 'two')}>change</button>
