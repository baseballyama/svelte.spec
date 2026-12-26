<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, log, number, read, text } from './page.svelte.js';
	import C6_0 from './C6_0.svelte';

	let { p0 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c1 teardown'));
	const d6 = {
		get current() {
			return [C6_0][read(3)[0]];
		}
	};
</script>

<i id="5" {@attach element}>{text(p0)}
	<d6.current p0={p0} bind:this={bound[6]} />
</i>
