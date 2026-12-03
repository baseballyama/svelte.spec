<script>
	import Inner from './Inner.svelte';
	let value = '';
</script>

<button on:click={() => (value += 'x')}>x</button>
<Inner {value} />
