<script>
	import C4 from "./C4.svelte";
	import C5 from "./C5.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s3 " + a);
</script>
<C4 a={3 + 4}>{#if a < 2}<C5 a={3 + 4} b="p3" /><mesh title={b}>t3a{a}</mesh>{:else}<mesh>t3b{b}</mesh>{/if}</C4><mesh title={a}><C5 a={3 + 4} b="p3" />{#if a < 3}<box>t3c{a}</box><mesh title={b}>t3d{b}</mesh>{:else}<C5 a={3 + 4} />{/if}</mesh>{@render children?.()}<C4 a={1} />
<style>
	:global(.x) { --mark: c3; }
</style>
