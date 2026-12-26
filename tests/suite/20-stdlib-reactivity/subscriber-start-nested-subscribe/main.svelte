<script>
	import { createSubscriber } from 'svelte/reactivity';

	let starts = 0;
	const subscribe = createSubscriber(() => {
		starts += 1;
		console.log('start ' + starts);
		if (starts === 1) d;
	});
	const d = $derived.by(() => {
		subscribe();
		return 0;
	});

	$effect(() => {
		subscribe();
		console.log('effect');
	});
</script>
