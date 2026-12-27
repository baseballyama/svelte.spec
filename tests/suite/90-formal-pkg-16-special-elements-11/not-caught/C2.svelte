<script>
	import { f, later, log, source } from './lib.svelte.js';
	let { up, ev } = $props();
	const d0 = $derived(f('d', {}, () => source.b));
	later(() => log(f('timer1', { boom: [0, 'd:1', 'timer1!'] }, () => d0)));
	$effect(() => log(f('e', {}, () => source.a)));
</script>

<button data-code onclick={() => log(f('click2', { boom: ['click2!'] }))}><b>b</b></button>
