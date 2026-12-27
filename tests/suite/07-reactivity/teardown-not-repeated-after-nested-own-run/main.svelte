<script>
	import { flushSync } from 'svelte';

	let t = $state(0);

	$effect(() => {
		const n = t;
		if (n === 1) {
			t = 2;
			flushSync();
			return;
		}
		if (n === 0) return () => console.log('teardown of run 0');
	});
</script>

<button onclick={() => (t = 1)}>t</button>
