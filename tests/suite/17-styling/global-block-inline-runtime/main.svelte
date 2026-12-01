<script>
	import Child from './Child.svelte';
</script>

<div class="a"><Child /></div>
<section class="s">s</section>

<style>
.a :global .child { color: red; }
.s :global.y { color: blue; }
</style>
