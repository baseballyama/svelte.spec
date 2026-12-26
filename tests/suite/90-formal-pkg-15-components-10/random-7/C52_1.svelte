<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f1, log, number, text } from './page.svelte.js';
	import C64_0 from './C64_0.svelte';
	import C64_1 from './C64_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c52 teardown'));
	const d64 = {
		get current() {
			return [C64_0, C64_1][p0[0]];
		}
	};
</script>

<i id="60" {@attach element}>{text(p2)}
	<i id="61" {@attach element}>{text(p2)}
		<i id="62" transition:f1 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
		<i id="63" transition:f1 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
	</i>
	<d64.current p0={p0} p1={p1} p2={p2} bind:this={bound[64]} />
</i>
