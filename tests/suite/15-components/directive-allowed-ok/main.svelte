<script>
	import Child from './Child.svelte';
	let x = $state(0);
	let obj = $state({});
	function f() {}
</script>

<Child a="1" b={x} {x} {...obj} bind:value={x} bind:this={obj.c} {@attach f} c={(x, x)} --color="red" />
