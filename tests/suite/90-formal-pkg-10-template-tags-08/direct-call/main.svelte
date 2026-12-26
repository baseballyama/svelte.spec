<script>
	import { attempt } from './lib.js';
	import C from './C.svelte';
	let o = $state({});
	let r = $state('');
</script>

{#snippet a(x)}<i>{x}</i>{/snippet}{#snippet b(f)}<i>{attempt(() => f())}</i><i>{attempt(() => f(f))}</i>{/snippet}
<p><i>{attempt(() => a())}</i><i>{attempt(() => a(1))}</i><i>{attempt(() => a('x', 2))}</i><i>{attempt(() => a(a))}</i><i>{attempt(() => a(undefined))}</i><i>{attempt(() => a({ x: 1 }))}</i><i>{attempt(() => [a][0]())}</i><i>{attempt(() => (o.f || a)(null))}</i></p>{@render b(a)}<C {a}>x</C>{r}<button onclick={() => { r = attempt(() => a()) }}>call</button>{@render a(3)}
