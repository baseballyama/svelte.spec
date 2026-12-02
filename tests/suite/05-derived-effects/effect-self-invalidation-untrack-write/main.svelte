<script>
	import { untrack } from 'svelte';

	let count = $state(0);
	let reset = $state(false);

	$effect(() => {
		if (reset) {
			count = 0;
			reset = false;
			return;
		}
		if (count <= 10) {
			untrack(() => count++);
		} else {
			count = 'Over 10';
		}
	});
</script>

<p>{count}</p>
<button onclick={() => count++}>increment</button>
<button onclick={() => (reset = true)}>reset</button>
