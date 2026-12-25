<script>
	import Child from './Child.svelte';

	let status = $state(0);
	let broken = $state(false);
	const deferred = Promise.withResolvers();

	function boom() {
		throw new Error('boom');
	}
</script>

<button onclick={() => (status = 1)}>go</button>
<button onclick={() => (broken = true)}>fail</button>
<button onclick={() => deferred.resolve('done')}>resolve</button>
<div>{await (status === 0 ? '' : deferred.promise)}</div>

<svelte:boundary>
	{#if broken}{boom()}{/if}
	{#snippet failed()}<Child {status} />{/snippet}
</svelte:boundary>
