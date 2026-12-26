<script>
	import { none } from './lib.js';
</script>

{#snippet f({ a = 1, b: { c } = none })}<i>{a}{c}</i>{/snippet}{@render f({})}
