<script>
	import Scene from './Scene.svelte';
	const before = document.head.querySelectorAll('style').length;
	$effect(() => { console.log(document.head.querySelectorAll('style').length - before); });
</script>
<Scene />
<hr />
