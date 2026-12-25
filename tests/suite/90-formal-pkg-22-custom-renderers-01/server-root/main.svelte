<script>
	import Dom from "./Dom.svelte";
	console.log("main");
</script>
<box>a<Dom /></box>
<style>
	:global(.x) { --mark: main; }
</style>
