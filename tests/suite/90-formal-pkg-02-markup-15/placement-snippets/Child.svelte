<script>
	import Block from './Block.svelte';
	let { a, b } = $props();
</script>

{#snippet s()}<button>t</button>{/snippet}{#if a}<button><i>{@render s()}</i></button>{/if}{#if b}<Block><p><Block>z</Block></p></Block>{/if}<div>{@render s()}</div>
