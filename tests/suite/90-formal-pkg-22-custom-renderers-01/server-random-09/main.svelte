<script>
	import C1 from "./C1.svelte";
	import C2 from "./C2.svelte";
	import C3 from "./C3.svelte";
	console.log("s0 " + 1);
</script>
<svelte:head><meta name="m0" content={1} /></svelte:head><div>t0a{"m"}</div><C3 a={2} b="p0">{#key 1}<C3 a={2} b="p0" /><div>t0b{"m"}</div>{/key}{#key 1}<section>t0c{"m"}</section><C2 a={3 + 4} b="p0" />{/key}</C3><C1 a={1} />
