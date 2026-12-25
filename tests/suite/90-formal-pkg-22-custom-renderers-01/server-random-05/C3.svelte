<script>
	import C4 from "./C4.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s3 " + a);
</script>
<mesh>{#key a}<mesh>t3a{a}</mesh>{/key}</mesh>{@render children?.()}<C4 a={1} />
