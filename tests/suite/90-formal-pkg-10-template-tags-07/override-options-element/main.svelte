<svelte:options preserveWhitespace /><script>
	import Slots from './Slots.svelte';
	import Has from './Has.svelte';
	import Other from './Other.svelte';
</script><output><svelte:component this={Slots}>  {#snippet children()}block{/snippet}</svelte:component><svelte:component this={Slots}><!-- c -->{#snippet children()}block{/snippet}</svelte:component><svelte:component this={Has} n="white space"> </svelte:component><Has n="slot"><p slot="s">p</p> </Has><Has n="slot only"><p slot="s">p</p></Has><Other /></output>