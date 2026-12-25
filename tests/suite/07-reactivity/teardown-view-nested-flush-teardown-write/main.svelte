<script>
	import { flushSync } from 'svelte';

	let s = $state(0);
	let t = $state(0);

	$effect(() => {
		s;
		return () => {
			t = 5;
		};
	});

	$effect(() => {
		if (s === 1) flushSync();
	});

	$effect(() => {
		t;
		return () => console.log(`${s} ${t}`);
	});
</script>

<button onclick={() => (s = 1)}>s</button>
