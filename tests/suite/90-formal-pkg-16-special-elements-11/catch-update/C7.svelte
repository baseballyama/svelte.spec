<script>
	import { f, log, source } from './lib.svelte.js';
	let { up, ev } = $props();
	$effect(() => log(f('last', {}, () => source.a)));
</script>

<p>{#if true}{f('rest', {}, () => source.a)}{/if}</p>
