<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import Render from './Render.svelte';

	let current = $state(A);
</script>

<button onclick={() => (current = B)}>swap</button>
<Render Component={current} />
