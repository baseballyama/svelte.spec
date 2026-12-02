<script>
	import Child from './Child.svelte';
	let promise = $state(Promise.resolve(1));
</script>

<button onclick={() => (promise = new Promise(() => {}))}>pending</button>
<button onclick={() => (promise = 2)}>value</button>
<output>{#await promise}<i>pending</i>{:then v}<Child {v} />{/await}</output>
