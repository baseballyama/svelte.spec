<script>
	import { page, child } from './page.js';
	import A from './A.svelte';

	let s0 = $state(1);
	let s1 = $state(0);
	let d0 = $derived.by(() => { const v0 = s0; return v0 * 2; });
	export const used = { page, child };

	Object.assign(page, {
		watch: [() => d0, () => s0],
		run: [
			() => { s1 = 5; },
			() => { s0 = 3; },
			() => { s0 = 4; }
		]
	});
</script>

<b data-text="parent">{#if true}{d0}{/if}</b>
<A
	bind:x={d0}
/>
