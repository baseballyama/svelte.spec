<script>
	import { attempt } from './lib.js';
	import C from './C.svelte';
	let o = $state({ x: 1 });
	let r = $state('');
</script>

{#snippet a(x)}<i>{x}</i>{/snippet}{#snippet b(f)}<i>{attempt(() => String(f))}</i>{/snippet}
<p><i>{attempt(() => String(a))}</i><i>{attempt(() => '' + a)}</i><i>{attempt(() => a + '')}</i><i>{attempt(() => a + 1)}</i><i>{attempt(() => -a)}</i><i>{attempt(() => a * 2)}</i><i>{attempt(() => a < 1)}</i><i>{attempt(() => o[a])}</i><i>{attempt(() => String([a]))}</i><i>{attempt(() => [1, [null, a]] + '')}</i><i>{attempt(() => a === 1)}</i><i>{attempt(() => String([1, null]))}</i></p>{@render b(a)}<C {a}>x</C>{r}<button onclick={() => { r = attempt(() => 'x' + a) }}>call</button>
