<svelte:options customRenderer="./renderer.js" />

<script>
	let s = $state("x1");
	export function set(v) {
		s = v;
	}
</script>

<item Title={s}><a-B><ns:leaf id="x1">x1</ns:leaf>{#each ["x1"] as v0}b{/each}{#if false}{:else}hi{"hi"}{/if}</a-B></item>
