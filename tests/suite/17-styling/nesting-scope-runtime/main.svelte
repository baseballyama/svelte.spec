<script>
	import Child from './Child.svelte';
	let on = $state(false);
</script>

<button onclick={() => (on = true)}>on</button>
<div class="k own" class:on><span>own</span><Child /></div>

<style>
div {
	&.on { color: red; outline-style: dotted; }
	span { font-weight: bold; }
	p { font-weight: bold; }
}
:global(div.on.k) { color: green; }
</style>
