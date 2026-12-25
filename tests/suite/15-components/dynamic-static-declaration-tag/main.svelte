<script>
	import A from './A.svelte';
	import B from './B.svelte';

	let picked = $state(A);
</script>

<button onclick={() => (picked = B)}>swap</button>
{#if true}
	{let Plain = picked}
	{let Reactive = $derived(picked)}
	<button onclick={() => (Plain = B)}>assign</button>
	<div><Plain /></div>
	<div><Reactive /></div>
{/if}
