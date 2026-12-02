<script>
	await Promise.resolve();
	let color = $state('red');
	let width = $state('100px');
</script>

{#if color}
	<div style:color={color}></div>
	<div style:width={width}></div>
	<button onclick={() => (width = '1px')}>width</button>
{/if}

{#if color}
	<div style:color></div>
	<div style:width></div>
	<button onclick={() => (width = '2px')}>width</button>
{/if}
