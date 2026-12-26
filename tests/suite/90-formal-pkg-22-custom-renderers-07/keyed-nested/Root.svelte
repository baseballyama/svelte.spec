<script>
	import Wrap from './Wrap.svelte';
	import { state } from './state.svelte.js';
</script>
{#each state.l as i (i)}<Wrap i={i} />{/each}
