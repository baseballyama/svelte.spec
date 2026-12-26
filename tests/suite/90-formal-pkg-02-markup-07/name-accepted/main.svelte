<script>
	import C from './C.svelte';
	let { s = 1 } = $props();
</script>

<p a0-.b="1" a,b="2" é="3" a`b="4" _="5"></p>
<C 1a="1" a@b="2" />
