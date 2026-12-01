<script>
	import { untrack } from 'svelte';
	let count = $state(1);
	let evaluations = $state(0);
	let d = $derived.by(() => {
		untrack(() => {
			evaluations += 1;
		});
		return count * 2;
	});
</script>

<button onclick={() => count++}>inc</button>
<p>{d}</p>
<output>{evaluations}</output>
