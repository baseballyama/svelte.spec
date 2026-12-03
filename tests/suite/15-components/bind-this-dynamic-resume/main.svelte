<script>
	import A from './A.svelte';
	import B from './B.svelte';

	let Current = $state(A);
	let instance = $state(null);
</script>

<button onclick={() => (Current = B)}>B</button>
<button onclick={() => (Current = A)}>A</button>
<Current bind:this={instance} />
<output>{instance?.name ?? 'null'}</output>
