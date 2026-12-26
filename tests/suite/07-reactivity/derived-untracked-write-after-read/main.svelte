<script>
	import { untrack } from 'svelte';

	let s = $state(0);
	let once = true;
	const d = $derived.by(() => {
		if (once) {
			once = false;
			untrack(() => (s += 1));
		}
		return 0;
	});

	$effect(() => {
		console.log(s);
		d;
	});
</script>
