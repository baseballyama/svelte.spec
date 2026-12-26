<script>
	import { J, probe } from './lib.js';
	let n = $state(1);
	let k = $state('x');
	let u = $state();
	let on = $state(true);
</script>

{#snippet f({ a, b: { c = a + n } = {}, [k]: d } = { a: n * 10, x: 'dx', y: 'dy' }, [g, ...r] = [k, n, 0], h = J(r) + a)}<p><b {@attach probe(c)}>{a} {c}</b>{#if on}<u {@attach probe(a)}>{d}<i>{g} {J(r)} {h}</i></u>{/if}</p>{/snippet}{@render f(u)}{@render f({ a: 0, x: 'X', y: 'Y' }, [1, 2])}<button onclick={() => { n += 1 }}>x</button><button onclick={() => { k = 'y' }}>x</button><button onclick={() => { u = u === undefined ? { a: 'A', b: { c: 'C' } } : undefined }}>x</button><button onclick={() => { on = !on; n += 1 }}>x</button>
