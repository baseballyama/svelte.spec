<script>
	import { J, set } from './lib.js';
</script>

{#snippet f([a, , b, c = a], [x, ...y], [...z])}<i>{a} {b} {c} {x} {J(y)} {J(z)}</i>{/snippet}{@render f(set, set, set)}{@render f([1], [2], [])}{@render f(set, 'xyz', 'xy')}
