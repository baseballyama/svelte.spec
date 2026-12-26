<script>
	import { none } from './lib.js';
</script>

{#snippet f({ a, [none.x]: b })}<i>{a}{b}</i>{/snippet}{@render f({ a: 1 })}
