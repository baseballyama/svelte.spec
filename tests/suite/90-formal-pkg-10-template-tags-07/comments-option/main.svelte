<script>
	import Has from './Has.svelte';
	import Slots from './Slots.svelte';
	import Self from './Self.svelte';
</script><output><Has n="comment"><!-- c --></Has><Has n="in white space"> <!-- c --> </Has><Has n="white space"> </Has><Has n="snippet block">{#snippet row()}r{/snippet}</Has><Has n="with a snippet block">{#snippet row()}r{/snippet}<!-- c --></Has><Has n="with a slot"><p slot="s">p</p><!-- c --></Has><Has n="slot"><p slot="s">p</p> </Has><svelte:component this={Has} n="svelte:component"><!-- c --></svelte:component><Slots>a <!-- c --> b</Slots><Self /></output>