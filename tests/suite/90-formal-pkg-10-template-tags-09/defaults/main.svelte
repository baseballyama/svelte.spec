<script>
	import { J } from './lib.js';
	let n = $state(1);
	let a = $state('outer');
	let u = $state();
</script>

{#snippet f(a, b = a + n, c = [a, b], d = J(c))}<i>[{a}][{b}][{J(c)}][{d}]</i>{/snippet}{@render f(1)}{@render f(1, undefined, u, 'd')}{@render f(2, null, 0, '')}{@render f(3, false)}{@render f(u, 5)}<b>{a}</b>
