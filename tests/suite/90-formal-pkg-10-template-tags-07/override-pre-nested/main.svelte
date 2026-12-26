<script>
	import Slots from './Slots.svelte';
	import Has from './Has.svelte';
	import Other from './Other.svelte';
</script><output><pre>{#snippet s()}<Slots> {#snippet children()}block{/snippet}</Slots>{/snippet}{@render s()}{#each [1] as v}<Has n="each"> </Has>{/each}<Slots><svelte:component this={Slots}>  {#snippet children()}block{/snippet}</svelte:component></Slots><Other /></pre></output>