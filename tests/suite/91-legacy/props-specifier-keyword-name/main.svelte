<script>
	import Child from './Child.svelte';
	let c = 'big';
</script>

<Child class={c} /><Child />
<button on:click={() => (c = 'small')}>x</button>
