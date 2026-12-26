<script>
	import Child from './Child.svelte';
</script>

<p>{#snippet g()}<p>a<div></div>{/snippet}<Child></Child><span>b</p>
