<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, log, number, text } from './page.svelte.js';
	import C2_0 from './C2_0.svelte';
	import C2_1 from './C2_1.svelte';
	import C11_0 from './C11_0.svelte';
	import C11_1 from './C11_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c1 teardown'));
	const d2 = {
		get current() {
			return [C2_0, C2_1][p0[0]];
		}
	};
	const d11 = {
		get current() {
			return [C11_0, C11_1][p0[0]];
		}
	};
</script>

<d2.current p0={p0} p1={p1} p2={p2} bind:this={bound[2]} />
<d11.current p0={p0} p1={p1} p2={p2} bind:this={bound[11]} />
<i id="19" {@attach element}>{text(p2)}</i>
