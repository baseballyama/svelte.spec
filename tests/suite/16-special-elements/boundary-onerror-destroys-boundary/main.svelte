<script>
	import Child from './Child.svelte';
	let exception = $state();
	const onerror = (e) => {
		exception = e;
	};
</script>

{#if !exception}
	<p>condition is {String(!exception)}</p>
	<svelte:boundary {onerror}>
		<Child />
		{#snippet failed()}<p>failed</p>{/snippet}
	</svelte:boundary>
{/if}
{#if exception}
	<p>caught error: {exception}</p>
{/if}
