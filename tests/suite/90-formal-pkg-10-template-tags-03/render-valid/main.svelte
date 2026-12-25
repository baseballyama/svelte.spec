<script>
	import C from './C.svelte';
	let o = { s: 1 }, call = 's', y = 1, z = 2;
</script>

{#snippet s(x)}x{/snippet}
{@render s(1)}
{@render ((s(1)))}
{@render s?.(1)}
{@render (o?.s)()}
{@render o?.s(1)}
{@render o["call"]()}
{@render o[`call`]()}
{@render s.bind(null)()}
{@render (s?.call)()}
{@render (s?.bind(null))()}
{@render s(1)(2)}
{@render o.call.s()}
{@render call.s()}
{@render (s.call, s)()}
{@render o.caller()}
{@render s([...o])}
{@render s((...a) => a)}
{@render o(...o)()}
