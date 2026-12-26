<script>
	import { probe } from './lib.js';
	let s = $state(undefined);
	let n = $state(1);
</script>

{#snippet a(n)}<i {@attach probe('a' + n)}>a{n}</i>{/snippet}{#snippet b(n)}<b {@attach probe('b' + n)}>b{n}</b><u>{n}</u>{/snippet}<p>[{@render s?.(n)}]</p><button onclick={() => { s = a }}>x</button><button onclick={() => { s = null }}>x</button><button onclick={() => { s = b }}>x</button><button onclick={() => { s = undefined }}>x</button><button onclick={() => { n += 1 }}>x</button>
