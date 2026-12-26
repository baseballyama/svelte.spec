<script>
	import Box from './Box.svelte';
	let { on, xs, children, a = 'a of the child' } = $props();
</script>{#if on}<p>{a}{@render children()}</p>{/if}{#each xs as v}({v}{@render children()}){/each}<Box>{@render children()}{a}</Box>{#snippet s(a)}[{a}{@render children()}]{/snippet}{@render s('s')}