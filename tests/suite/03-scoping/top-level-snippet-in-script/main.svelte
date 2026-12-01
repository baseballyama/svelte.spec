<script>
	let name = $state('world');
	const a = plain;
	const b = withState;
	console.log(typeof plain, typeof withState);
</script>

{#snippet plain()}
	<p>plain</p>
{/snippet}

{#snippet withState()}
	<p>hello {name}</p>
{/snippet}

{@render a()}
{@render b()}
