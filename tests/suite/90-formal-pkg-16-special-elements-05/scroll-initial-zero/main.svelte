<script>
	import { host } from './host.js';
	import Child from './Child.svelte';

	host.reset({ scrollX: 0, scrollY: 0 });
	const s = $state({ v0: 250, v1: 40 });
	let shown = $state(true);

	export const page = {
		...host,
		variables: () => [s.v0, s.v1].map(host.name),
		assign: (i, value) => void (s[`v${i}`] = value),
		show: (value) => void (shown = value)
	};
</script>

{#if shown}<Child {s} />{/if}
