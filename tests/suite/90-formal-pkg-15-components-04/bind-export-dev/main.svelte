<script>
	import Child from './Child.svelte';
	let x = $state("parent");
	let f = $state(undefined);
	let n = $state(1);
	const steps = [
		() => { n = 2; },
		() => { x = "changed"; }
	];
</script>

<button onclick={() => steps.shift()()}>next</button>
<i>{x}</i>
<Child bind:value={x} a={n} bind:f />
