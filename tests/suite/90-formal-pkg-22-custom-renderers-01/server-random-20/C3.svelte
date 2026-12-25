<script>
	import C4 from "./C4.svelte";
	import C5 from "./C5.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s3 " + a);
</script>
{#each [] as x}<box><box>t3a{x}</box><mesh>t3b{a}</mesh></box>{:else}t3c{a}{/each}{#each [] as x}<mesh>t3d{x}</mesh>{#key a}<C5 a={3 + 4} /><C4 a={2} />{/key}{:else}t3e{a}{/each}<C4 a={2}>{#key a}<C4 a={2} b="p3" />{/key}</C4><C4 a={1} />
