<script>
	import { untrack } from 'svelte';
	let count = $state(0);
	function fallback() {
		untrack(() => count++);
		return 1;
	}
</script>

{#each [{}, { a: 2 }, {}] as { a = fallback() }}<div>{a} {a} {a}</div>{/each}
<p>{count}</p>
