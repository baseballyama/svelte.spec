<svelte:options customRenderer="./renderer.js" />

<script>
	let s = $state("hi");
	export function set(v) {
		s = v;
	}
</script>

<myEl Title={s==="hi"?"a":null} k="b">{s}{#if false}{s}{:else}x1{"b"+s}{/if}</myEl><a-B data-x={"x1"+s}>hi{#each ["b"] as v0}{/each}</a-B>
