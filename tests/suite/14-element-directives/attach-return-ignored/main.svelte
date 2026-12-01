<script>
	let show = $state(true);
	const returnsNumber = () => 5;
	const returnsObject = () => ({ destroy: () => console.log('not called') });
</script>

<button onclick={() => (show = false)}>hide</button>
{#if show}
	<div {@attach returnsNumber} {@attach returnsObject}></div>
{/if}
