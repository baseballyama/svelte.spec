<script>
	import { J } from './lib.js';
</script>

{#snippet f(a = J(b), b = 1)}<i>[{a}]{b}</i>{/snippet}{@render f(null, 2)}
