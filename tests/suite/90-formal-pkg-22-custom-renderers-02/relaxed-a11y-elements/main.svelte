<svelte:options customRenderer="./renderer.js" />
<script>
	import Child from './Child.svelte';
	let { f } = $props();
</script>
<img src="a.png">
<a>x</a>
<h1></h1>
<div role="buton" aria-hiden="true" tabindex="3"></div>
<label>x</label>
<marquee>x</marquee>
<iframe src="a"></iframe>
