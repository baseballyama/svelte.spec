<script>
	import Child from './Child.svelte';

	let array = $state([1, 2, 3, 4]);
</script>

<button onclick={() => array.push(0)}>add</button>
<Child {array} />
