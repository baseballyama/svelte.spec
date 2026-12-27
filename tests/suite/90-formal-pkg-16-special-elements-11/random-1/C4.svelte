<script>
	import { f, later, log, source } from './lib.svelte.js';
	let { up, ev } = $props();
	later(() => log(f('f18', {}, () => source.c, () => source.b)));
	later(() => log(f('f19', { boom: [0, '2', 'f19!'] }, () => source.a)));
	const d2 = $derived(f('f20', {}, () => source.a));
</script>


