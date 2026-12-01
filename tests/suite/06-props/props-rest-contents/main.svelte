<script>
	import Child from './Child.svelte';

	let e = $state(1);
</script>

<button onclick={() => e++}>inc</button>
<Child a={1} b={2} c-d={3} {e} f="x" />
