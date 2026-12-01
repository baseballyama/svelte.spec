<script>
	import { flushSync } from 'svelte';
	let s = $state(0);
	let t = $state(0);
	$effect(() => {
		if (t === 1) {
			t = 2;
			flushSync();
		}
		console.log('read ' + s);
	});
</script>

<button onclick={() => (t = 1)}>t</button>
<button onclick={() => (s = 5)}>s</button>
