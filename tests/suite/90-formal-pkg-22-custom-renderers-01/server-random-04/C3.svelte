<script>
	import C4 from "./C4.svelte";
	import C5 from "./C5.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s3 " + a);
</script>
<svelte:head><meta name="m3" content={a} /></svelte:head>{#each [] as x}<section><C5 a={3 + 4} />{@html "<i>h3</i>"}</section>{:else}t3a{b}{/each}{@render children?.()}<C4 a={1} />
