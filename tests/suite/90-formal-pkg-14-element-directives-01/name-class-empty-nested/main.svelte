<script>
	import Child from './Child.svelte';
	let { a, b, c, color, top } = {};
	function f() {
		return act;
	}
	function act() {}
</script>

{#each [a] as i}{#if i}<p><b class:></b></p>{/if}{/each}
