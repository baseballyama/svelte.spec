<svelte:options customRenderer="./a.js" />
<script>
	import { state } from './state.svelte.js';
</script>
{#snippet shown()}<svelte:element this={'four'} {...{ u: state.w }}></svelte:element>{/snippet}{@render shown()}
