<script>
	import A from './A.svelte';
	import B from './B.svelte';

	let Current = $state(A);
	let instance = $state();
</script>

<button onclick={() => (Current = B)}>switch</button>

<Current bind:this={instance} />

<output>{instance?.name}</output>
