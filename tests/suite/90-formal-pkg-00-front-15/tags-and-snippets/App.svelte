<script>
	import { log, boom, raw } from './helpers.js';

	let s = $state(1);
	let missing = $state(null);
	const markup = raw(log('raw', ' <em>raw</em> '));
</script>

{#if true}{@debug s, c}{log('first', 'x')}{#snippet show(a, { b } = { b: 9 })}<u>{a}{b}{c}</u>{/snippet}{@render show(log('arg', 5), { b: 6 })}{@render show(7)}{@const c = log('const', s + 1)}{@const { d } = log('second', { d: c + 1 })}{d}{/if}{@render missing?.(boom('argument'))}{@render markup()}{#snippet count(n)}{n}{#if n > 0}{@render count(n - 1)}{/if}{/snippet}{@render count(3)}
