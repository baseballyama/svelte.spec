<script>
	import Child from './Child.svelte';
</script>

<p>p</p>
<Child />

<style>
@-webkit-keyframes wobble { from { opacity: 0; } }
p { ANIMATION-NAME: wobble; }
:global(.child) { animation: 1s wobble; }
</style>
