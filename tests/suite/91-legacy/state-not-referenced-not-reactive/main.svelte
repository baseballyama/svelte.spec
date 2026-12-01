<script>
	import { afterUpdate } from 'svelte';
	let hidden = 0;
	let shown = 0;
	function bump() {
		hidden += 1;
	}
	afterUpdate(() => console.log('update'));
</script>

<button on:click={bump}>bump</button>
<button on:click={() => (shown += 1)}>{shown}</button>
