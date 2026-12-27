<script>
	import { flushSync, untrack } from 'svelte';

	let step = $state(0);
	let dep = $state(0);
	let trigger = $state(0);

	$effect(() => {
		console.log(`run ${step} ${dep}`);
		if (step === 0 || untrack(() => trigger) === 1) return;
		trigger = 1;
		flushSync();
		console.log('end');
	});

	$effect(() => {
		if (trigger === 1) dep = 1;
	});
</script>

<button onclick={() => step++}>step</button>
