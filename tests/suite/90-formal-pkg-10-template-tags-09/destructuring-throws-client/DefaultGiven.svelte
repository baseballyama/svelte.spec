<script>
	import { none } from './lib.js';
</script>

{#snippet f(a, b = none.x)}<i>{a}{b}</i>{/snippet}{@render f(1, 2)}
