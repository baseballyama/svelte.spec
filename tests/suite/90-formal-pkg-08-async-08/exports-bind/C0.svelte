<script>
	import { api } from './api.svelte.js';

	const x0 = 3;
	const x1 = await api.load(0);
	const x2 = x1 + x0;
	const x3 = $derived(await api.load(1, api.s[0]));
	const x4 = await (async () => {
		const x5 = await api.load(2);
		return { get v() { return x5; } };
	})();
	export function get0() { return x0; }
	export function get1() { return x1; }
	export function get2() { return x2; }
	export function get3() { return x3; }
	export function get4() { return x4.v; }
</script>

<p id="t0-0">{x3}</p>
