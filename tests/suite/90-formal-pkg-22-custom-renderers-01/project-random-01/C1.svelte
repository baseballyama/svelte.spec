<svelte:options customRenderer="./a/other.js" />
<script>
	import C2 from "./a/b/C2.svelte";
	import C3 from "./kit2/sub/C3.svelte";
	import C4 from "./kit2/sub/C4.svelte";
	import C6 from "./a/C6.svelte";
</script>
<group>t1a<C2 /></group><group><C3 /></group><box>t1b<C4 /></box><C6 /><group>t1c</group>
