<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	globalThis.Later_runes = A;
	let show = $state(false);
	const steps = [
		() => { Later_runes = B; },
		() => { show = true; },
		() => { Later_runes = C; }
	];
	const next = () => steps.shift()();
</script>

<button onclick={next}>next</button>
<Later_runes />{#if show}<Later_runes />{/if}
