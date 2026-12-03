<script>
	import C from './C.svelte';
	let n = 'a';
</script>

<C><my-el><span slot={n}>x</span></my-el></C>
<button on:click={() => (n = 'b')}>b</button>
