<svelte:options customRenderer={"#gl"} />
<script>
	import C2 from "./C2.svelte";
	import C3 from "../a/C3.svelte";
	import C4 from "../a/b/C4.svelte";
	import C5 from "../a/b/C5.svelte";
	import C6 from "../a/b/C6.svelte";
</script>
<mesh>t1a<C2 /></mesh><C3 /><mesh>t1b<C4 /></mesh><group>t1c<C5 /></group><mesh>t1d<C6 /></mesh><box>t1e</box>t1f
