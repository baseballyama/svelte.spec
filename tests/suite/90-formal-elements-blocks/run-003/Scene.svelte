<svelte:options customRenderer="./renderer.js" />

<script>
	let s = $state("b");
	export function set(v) {
		s = v;
	}
</script>

{"u"+s}{#if s==="b"}q{"p"+s}{:else}<ns:leaf Title="q"></ns:leaf><my-el>p{"u"}</my-el>{/if}
