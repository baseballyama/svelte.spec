<script>
	import { flushSync, untrack } from 'svelte';
	let s = $state(0);
	let t = $state(0);
	$effect.pre(() => {
		console.log('A ' + s);
	});
	$effect.pre(() => {
		if (t === 1) {
			flushSync();
			s = untrack(() => s) + 1;
		}
	});
</script>

<button onclick={() => (t = 1)}>t</button>
<button onclick={() => (s = 10)}>s</button>
