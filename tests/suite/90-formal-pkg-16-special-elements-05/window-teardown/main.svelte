<script>
	import { host } from './host.js';
	import Child from './Child.svelte';

	host.reset({ innerWidth: 800, outerWidth: 1024, outerHeight: 768, devicePixelRatio: 1, scrollX: 7, scrollY: 120 });
	const s = $state({ v0: 1, v1: 2, v2: 3, v3: 4, v4: 5, v5: 6 });
	let shown = $state(true);

	export const page = {
		...host,
		variables: () => [s.v0, s.v1, s.v2, s.v3, s.v4, s.v5].map(host.name),
		assign: (i, value) => void (s[`v${i}`] = value),
		show: (value) => void (shown = value)
	};
</script>

{#if shown}<Child {s} />{/if}
