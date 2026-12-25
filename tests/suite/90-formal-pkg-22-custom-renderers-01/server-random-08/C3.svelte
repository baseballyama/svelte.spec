<script>
	import C4 from "./C4.svelte";
	import C5 from "./C5.svelte";
	import C6 from "./C6.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s3 " + a);
</script>
<C6 a={2} /><C5 a={3 + 4} b="p3">{#if a < 2}<mesh>t3a{a}</mesh>{:else}<C5 a={2} b="p3" />{/if}</C5><C6 a={3 + 4} b="p3" /><C4 a={1} />
