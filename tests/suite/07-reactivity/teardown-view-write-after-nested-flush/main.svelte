<script>
	import { flushSync } from 'svelte';

	let s = $state(0);
	let t = $state(0);

	$effect(() => {
		if (s === 1) {
			t = 1;
			flushSync();
			t = 2;
			flushSync();
		}
	});

	$effect(() => {
		s;
		return () => console.log(`${s} ${t}`);
	});
</script>

<button onclick={() => (s = 1)}>s</button>
