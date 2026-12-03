<script>
	import Component from './Component.svelte';
	let visible = false;
</script>

<div on:some-event={() => (visible = !visible)}>toggle</div>
<Component on:event-name={() => (visible = !visible)} on:click-now={(e) => console.log(e.type)} />
{#if visible}
	<p>hello!</p>
{/if}
