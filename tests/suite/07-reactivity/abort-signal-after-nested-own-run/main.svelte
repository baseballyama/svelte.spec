<script>
	import { flushSync, getAbortSignal } from 'svelte';

	let t = $state(0);

	$effect(() => {
		if (t === 1) {
			const signal = getAbortSignal();
			t = 2;
			flushSync();
			console.log(getAbortSignal() === signal);
			console.log(signal.aborted);
		}
	});
</script>

<button onclick={() => (t = 1)}>t</button>
