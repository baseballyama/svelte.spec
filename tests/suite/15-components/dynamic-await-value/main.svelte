<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import Sibling from './Sibling.svelte';
	let current = $state(A);
</script>

<button onclick={() => (current = B)}>swap</button>
{#await current then C}<C /><Sibling />{/await}
