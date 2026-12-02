<script>
	import Child from './Child.svelte';
	let show = false;
</script>

<Child>{#if show}x{/if}</Child>
<button on:click={() => (show = true)}>x</button>
