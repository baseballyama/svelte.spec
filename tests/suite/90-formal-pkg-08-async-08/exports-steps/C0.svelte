<script>
	import { api } from './api.svelte.js';

	export const x0 = 3;
	export const x1 = await api.load(0);
	export const x2 = x1 + x0;
	let x3 = $derived(await api.load(1, api.s[0]));
	export const x4 = await (async () => {
		const x5 = await api.load(2);
		return { get v() { return x5; } };
	})();
	export const get3 = () => x3;
	export const get4 = () => x4.v;
</script>

<p id="t0-0">{x3}</p>
