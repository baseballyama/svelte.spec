<script>
	import { host } from './host.js';
	import Child from './Child.svelte';

	host.reset({ outerHeight: 768, scrollX: 0, scrollY: 10, devicePixelRatio: 1 });
	const s = $state({ v0: 1, v1: 2, v2: 3 });
	let shown = $state(true);

	export const page = {
		...host,
		variables: () => [s.v0, s.v1, s.v2].map(host.name),
		assign: (i, value) => void (s[`v${i}`] = value),
		show: (value) => void (shown = value)
	};
</script>

{#if shown}<Child {s} />{/if}
