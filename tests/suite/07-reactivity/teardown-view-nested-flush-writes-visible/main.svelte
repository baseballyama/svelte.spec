<script>
	import Reader from './Reader.svelte';
	import Writer from './Writer.svelte';

	const state = $state({ s: 0, t: 0, u: 0 });
</script>

{#if true}<Writer {state} />{/if}
{#if true}<Reader {state} />{/if}
<button onclick={() => (state.s = 1)}>s</button>
