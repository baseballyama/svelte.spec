<svelte:options customRenderer="./renderer.js" />

<script>
	let s = $state("a");
	export function set(v) {
		s = v;
	}
</script>

<my-el Title="b">a{s}{#if false}{:else}hi{"hi"}{/if}</my-el>
