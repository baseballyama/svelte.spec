<script>
	import { none } from './lib.js';
</script>

{#snippet f({ x: a = none.x, b })}<i>{a}{b}</i>{/snippet}{@render f({ x: 0, b: 1 })}
