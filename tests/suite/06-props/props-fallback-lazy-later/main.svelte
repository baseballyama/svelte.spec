<script>
	import Child from './Child.svelte';

	let p2 = $state(0);
	let p3 = $state(0);
	let p6 = $state();
	let p7 = $state();
</script>

<Child {p2} {p3} {p6} {p7} />

<button onclick={() => {
	p2 = undefined;
	p3 = undefined;
	p6 = undefined;
	p7 = undefined;
}}>undefined</button>
