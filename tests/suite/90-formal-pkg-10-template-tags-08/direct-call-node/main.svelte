<script>
	import { attempt } from './lib.js';
</script>

{#snippet a(x)}<i>{x}</i>{/snippet}<p><i>{attempt(() => a(document.body, 1))}</i><i>{attempt(() => a(document.body, a, null))}</i><i>{attempt(() => a(document.body, undefined))}</i><i>{attempt(() => a(1, a))}</i></p>
