<script>
	import Child from './Child.svelte';
	let count = $state(0);
	let show = $state(true);
	$effect.pre(() => {
		console.log('parent pre ' + count + ' dom=' + document.querySelector('p')?.textContent);
		return () => console.log('parent pre teardown');
	});
	$effect(() => {
		console.log('parent effect ' + count + ' dom=' + document.querySelector('p')?.textContent);
		return () => console.log('parent effect teardown');
	});
	console.log('parent script');
</script>

<p>{count}</p>
{#if show}
	<Child {count} />
{/if}
<button onclick={() => count++}>inc</button>
<button onclick={() => (show = false)}>hide</button>
