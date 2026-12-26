<script>
	import { none } from './lib.js';
</script>

{#snippet f({ x: a = none.x, b })}<i>{a}{b}</i>{/snippet}{@render f({ b: 1 })}
