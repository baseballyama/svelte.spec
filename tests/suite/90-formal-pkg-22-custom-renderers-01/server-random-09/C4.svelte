<script>
	let { a = 0, b = "d", children } = $props();
	console.log("s4 " + a);
</script>
<mesh title={b}><box>t4a{a}</box></mesh>{#if a < 4}<mesh>t4b{b}</mesh>{/if}<box><box>t4c{a}</box></box>
