<script>
	import { f, later, log, source } from './lib.svelte.js';
	let { up, ev } = $props();
	later(() => log(f('timer0', { boom: [0, '1', 'timer0!'] }, () => source.b)));
</script>


