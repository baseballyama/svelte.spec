<script>
	import { getAbortSignal } from 'svelte';
	let count = $state(0);
	let d = $derived.by(() => {
		const signal = getAbortSignal();
		const c = count;
		console.log('same ' + (signal === getAbortSignal()) + ' aborted ' + signal.aborted);
		signal.addEventListener('abort', () => console.log('derived abort ' + c + ' ' + signal.reason.name + ' ' + (signal.reason instanceof Error)));
		return c;
	});
	$effect(() => {
		const signal = getAbortSignal();
		const c = d;
		signal.addEventListener('abort', () => console.log('effect abort ' + c));
		console.log('effect ' + c);
	});
</script>

<button onclick={() => count++}>inc</button>
