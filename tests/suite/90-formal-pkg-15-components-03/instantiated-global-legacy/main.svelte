<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	globalThis.Later_legacy = A;
	let show = false;
	const steps = [
		() => { Later_legacy = B; },
		() => { show = true; },
		() => { Later_legacy = C; }
	];
	const next = () => steps.shift()();
</script>

<button onclick={next}>next</button>
<Later_legacy />{#if show}<Later_legacy />{/if}
