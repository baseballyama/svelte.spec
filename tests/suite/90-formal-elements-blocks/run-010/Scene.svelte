<svelte:options customRenderer="./renderer.js" />

<script>
	let s = $state("b");
	export function set(v) {
		s = v;
	}
</script>

{#each s==="a"?[]:s==="b"?["p","r","r"]:[] as v0}<my-el k="u" id="p"></my-el>{:else}{#if s==="b"}q{:else}r{"r"}{/if}{/each}
