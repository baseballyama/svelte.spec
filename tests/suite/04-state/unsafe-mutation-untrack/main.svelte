<script>
	import { untrack } from 'svelte';

	let count = $state(0);
	let other = $state(0);
	const obj = $state({ n: 0 });
	let doubled = $derived.by(() => {
		untrack(() => {
			other = count + 1;
			obj.n = count;
		});
		return count * 2;
	});
</script>

<button onclick={() => count++}>inc</button>
<p>{doubled} {other} {obj.n}</p>
