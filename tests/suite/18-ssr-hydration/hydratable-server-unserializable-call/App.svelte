<script>
	import { hydratable } from 'svelte';
	import Child from './Child.svelte';
	hydratable('k', () => 1);
	class Custom {}
	try {
		hydratable('s', () => Symbol('s'));
		console.log('no throw');
	} catch {
		console.log('threw');
	}
	try {
		hydratable('c', () => ({ nested: [new Custom()] }));
		console.log('no throw');
	} catch {
		console.log('threw');
	}
</script>

<svelte:boundary>
	<Child />
	{#snippet failed(e)}<p>failed {e}</p>{/snippet}
</svelte:boundary>
