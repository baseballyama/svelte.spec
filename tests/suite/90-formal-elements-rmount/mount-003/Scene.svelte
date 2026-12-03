<svelte:options customRenderer="./renderer.js" />

<script>
	let s = $state("x1");
	export function set(v) {
		s = v;
	}
</script>

b{s}<my-el data-x="b"><my-el>{#if false}x1{:else}hi{"hi"}{/if}{#each ["hi","hi"] as v0}{"x1"+s}{/each}</my-el>{"b"}</my-el>
