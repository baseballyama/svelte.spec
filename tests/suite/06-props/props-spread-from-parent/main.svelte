<script>
	import Child from './Child.svelte';

	let object = $state({ a: 1 });
</script>

<button onclick={() => (object.a++, (object.b = 'x'))}>change</button>
<Child {...object} />
