<script>
	import { getAbortSignal } from 'svelte';

	$effect(() => {
		getAbortSignal().addEventListener('abort', () => console.log('effect aborted'));
	});

	let value = $derived(await new Promise((resolve) => {
		getAbortSignal().addEventListener('abort', () => console.log('expression aborted'));
		resolve('value');
	}));
</script>

<p>{value}</p>
