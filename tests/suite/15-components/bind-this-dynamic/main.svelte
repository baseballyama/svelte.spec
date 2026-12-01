<script>
	import A from './A.svelte';
	import B from './B.svelte';
	let Current = $state(A);
	let instance = $state();
</script>

<button onclick={() => (Current = B)}>swap</button>
<Current bind:this={instance} />
<span>{instance?.name}</span>
