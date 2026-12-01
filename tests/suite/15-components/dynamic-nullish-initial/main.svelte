<script>
	import A from './A.svelte';
	let Current = $state(null);
</script>

<button onclick={() => (Current = A)}>set</button>
<Current label="!" />
