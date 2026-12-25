<script>
	import Dom from "./Dom.svelte";
	import Scene from "./Scene.svelte";
	console.log("main");
</script>
a<Scene a={1}><p>child</p><Dom /></Scene>b<div><Scene /></div><Dom />
