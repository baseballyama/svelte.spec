<script>
	import { onDestroy } from 'svelte';
	import { log } from './helpers.js';

	let { a = log('fallback', 'A'), b, c = 0, children, row } = $props();
	log('child');
	onDestroy(() => log('child gone'));
</script>

<p>{a}|{b}|{c}{@render children?.()}{#if row}{@render row('r')}{/if}</p>
