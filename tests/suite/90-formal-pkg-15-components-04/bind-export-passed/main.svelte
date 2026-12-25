<script>
	import Child from './Child.svelte';
	let x = $state("parent");
	const steps = [
		() => { x = "changed"; }
	];
</script>

<button onclick={() => steps.shift()()}>next</button>
<i>{x}</i>
<Child bind:value={x} a="1" />
