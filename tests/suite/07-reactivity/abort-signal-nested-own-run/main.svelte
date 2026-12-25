<script>
	import { flushSync, getAbortSignal, untrack } from 'svelte';

	let count = $state(0);
	let other = $state(0);
	let request = $state(false);
	let runs = 0;

	$effect(() => {
		const run = ++runs;
		const signal = getAbortSignal();
		signal.onabort = () => console.log('abort ' + run);
		console.log('start ' + run);

		if (run === 2) {
			other;
			untrack(() => (request = true));
			// runs the effect below, whose write runs this effect again
			flushSync();
			console.log(run + (signal.aborted ? ' aborted' : ' not aborted'));
		} else {
			count;
		}

		console.log('end ' + run);
	});

	$effect(() => {
		if (request) count = 2;
	});
</script>

<button onclick={() => (count = 1)}>count</button>
<button onclick={() => other++}>other</button>
