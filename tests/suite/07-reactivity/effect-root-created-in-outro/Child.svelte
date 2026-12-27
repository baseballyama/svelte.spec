<script>
	import { flushSync } from 'svelte';

	let { count, hide } = $props();
	let hidden = $state(false);

	$effect(() => {
		if (!hidden) return;
		hide();
		flushSync();
		$effect.root(() => {
			$effect(() => {
				console.log(count);
			});
		});
	});
</script>

<button onclick={() => (hidden = true)}>hide</button>
