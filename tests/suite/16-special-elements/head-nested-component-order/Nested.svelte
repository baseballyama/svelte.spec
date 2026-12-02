<script>
	let text = $state('foo');
</script>

<svelte:head>
	{@html '<meta name="spec-nested-html">'}
	<meta name="spec-nested" content={text} />
</svelte:head>
<button onclick={() => (text = 'bar')}>update</button>
