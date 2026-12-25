<script>
	import { host } from './host.js';
	import Child from './Child.svelte';

	host.reset({ outerWidth: 834, outerHeight: 422, devicePixelRatio: 89, scrollX: 282, scrollY: 260, activeElement: host.nodes[3], visibilityState: 'hidden' });
	const s = $state({ v0: 0, v1: 1, v2: 2, v3: 3, v4: 4, v5: 5, v6: 6, v7: undefined });
	let shown = $state(true);

	export const page = {
		...host,
		variables: () => [s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7].map(host.name),
		assign: (i, value) => void (s[`v${i}`] = value),
		show: (value) => void (shown = value)
	};
</script>

{#if shown}<Child {s} />{/if}
