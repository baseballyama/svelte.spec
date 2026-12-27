<script>
	import { acts } from './state.js';
	const o = { a: 'x', b: 'y' };
	const p = $state({ a: 'p' });
	let raw = $state(false);
	const chosen = $derived(raw ? o : p);
	acts.toggle = () => (raw = !raw);
</script>

<input data-el bind:value={chosen.a} />
