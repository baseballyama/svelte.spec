<script>
	import Child from './Child.svelte';
	let show = $state(true);
</script>

<div>{#if show}<Child><i>i</i></Child>{/if}<p>p</p></div>
<div><Child><Child><b>b</b></Child></Child><span>s</span></div>

<style>
	i + p { color: red; }
	b + span { color: red; }
</style>
