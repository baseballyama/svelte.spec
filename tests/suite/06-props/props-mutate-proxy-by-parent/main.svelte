<script>
	import Child from './Child.svelte';

	let array = $state([{ v: 1 }]);
</script>

<button onclick={() => array.push({ v: 2 })}>add</button>
<Child {array} />
