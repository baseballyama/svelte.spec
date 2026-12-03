<script>
	import { untrack } from 'svelte';
	let count = $state(0);
	let other = $state(0);
	let items = $state([{}, {}]);
	function fallback() {
		untrack(() => count++);
		return 'd';
	}
</script>

<button onclick={() => other++}>other</button>
<button onclick={() => (items[0] = {})}>replace</button>
<button onclick={() => items.reverse()}>reverse</button>
<output>{#each items as { a = fallback() }}<div>{a}{a}{other}</div>{/each}</output>
<p>{count}</p>
