<script>
	import Child from './Child.svelte';
	let on = $state(false);
</script>

<button onclick={() => (on = true)}>on</button>
<div class:on><span>own</span><Child /></div>

<style>
div {
	&.on { color: red; }
	span { font-weight: bold; }
	p { font-weight: bold; }
}
</style>
