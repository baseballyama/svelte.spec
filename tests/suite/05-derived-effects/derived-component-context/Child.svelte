<script>
	import { getContext } from 'svelte';

	let count = $state(1);
	let total = $derived(count * getContext('key'));
	let late = $derived(count * getContext('key'));
</script>

<button onclick={() => count++}>{total}</button>
<button onclick={() => console.log(late)}>read</button>
